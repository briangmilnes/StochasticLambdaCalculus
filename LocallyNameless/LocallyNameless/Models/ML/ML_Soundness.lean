/-
Preservation and progress for mini-ML: type substitution, weakening, term substitution,
pattern matching, store typing, and the type-soundness results. Arthur's counterpart is
`ln/ML_Soundness.v` (Charguéraud, July 2007).

Definitions: Arthur's `has_scheme_vars` and `has_scheme` are `has_scheme_vars typ_exn` and
`has_scheme typ_exn`; his tactic `pres` is not needed (no custom tactics, user decision).

Lemmas (17):

| #  | Arthur (Rocq)           | Lean                    | Note |
| -- | ----------------------- | ----------------------- | ---- |
| 1  | `pat_typing_typ_subst`  | `pat_typing_typ_subst`  | |
| 2  | `typing_typ_subst`      | `typing_typ_subst`      | takes `typ_exn_fresh` (gap 3) |
| 3  | `typing_typ_substs`     | `typing_typ_substs`     | takes `typ_exn_fresh` |
| 4  | `has_scheme_from_vars`  | `has_scheme_from_vars`  | takes `typ_exn_fresh` |
| 5  | `has_scheme_from_typ`   | `has_scheme_from_typ`   | |
| 6  | `typing_weaken`         | `typing_weaken`         | |
| 7  | `value_fv`              | `value_fv`              | Arthur's name; the lemma is "values are stable under substitution of a value" |
| 8  | `typing_trm_subst`      | `typing_trm_subst`      | |
| 9  | `typing_trm_substs`     | `typing_trm_substs`     | `Forall value ts` is `∀ v ∈ ts, value v` |
| 10 | `typing_pattern_match`  | `typing_pattern_match`  | hypothesis `Some ts = pat_match p t` oriented as `pat_match p t = some ts` |
| 11 | `pattern_match_values`  | `pattern_match_values`  | same orientation; conclusion `∀ v ∈ ts, value v` |
| 12 | `typing_stability`      | `typing_stability`      | gap 1: Arthur's proof ends in `Admitted`; proved here |
| 13 | `sto_typing_push`       | `sto_typing_push`       | |
| 14 | `fails_to_exception`    | `fails_to_exception`    | |
| 15 | `preservation_result`   | `preservation_result`   | `preservation typ_exn`, given `typ_exn_fresh` |
| 16 | `red_value_false`       | `red_value_false`       | proved; `progress_result` does not use it (see below) |
| 17 | `progress_result`       | `progress_result`       | `progress typ_exn`, for every `typ_exn` |

Three extra lemmas: `extends_push` (binding a fresh location extends a store typing; Arthur's
`exists (P & l ~ T)` step leaves it to automation), and the canonical-forms lemmas
`value_nat_inv` and `value_ref_inv`, which replace Arthur's nested `inversions` in the `app`,
`get`, and `set` cases of progress.

Gap 1. `typing_stability` (`E ! P |= t ~: T`, `extends P P'`, `phi_ok P'` imply
`E ! P' |= t ~: T`) is true. Arthur's script ends in `Admitted` after the comment
"(* COQBUG *)"; his intended proof was `induction* Typ`. The Lean proof is that induction:
every rule passes `P` through unchanged, the leaf rules `var`, `unit`, `nat`, `add`, and `loc`
take `phi_ok P'` from the hypothesis, and `loc` maps `binds l T P` to `binds l T P'` by
`extends`. `preservation_result` uses it, through `sto_typing_push` and the congruence
cases, and its `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`.

Progress, `let` case. Arthur picks fresh names, applies the induction hypothesis to the
bound term `t1`, and refutes its reduction with `red_value_false`. The rule `typing_let`
already requires `value t1`, so the Lean proof applies `red.let` directly.
-/
import LocallyNameless.Models.ML.ML_Infrastructure

namespace LN.ML

section
variable (typ_exn : typ)

/-- `t` has the scheme `M`, checked on names fresh for `L`. -/
def has_scheme_vars (L : Finset Atom) (E : env sch) (P : phi) (t : trm) (M : sch) : Prop :=
  ∀ Xs, fresh_names L M.arity Xs → typing typ_exn E P t (M ^ Xs)

/-- `t` has every instance of the scheme `M`. -/
def has_scheme (E : env sch) (P : phi) (t : trm) (M : sch) : Prop :=
  ∀ Vs, types M.arity Vs → typing typ_exn E P t (sch_open M Vs)

end

variable {typ_exn : typ}

/-- Type substitution preserves the typing of patterns. -/
theorem pat_typing_typ_subst {Z : Atom} {U : typ} {Us : List typ} {p : pat} {T : typ}
    (h : pat_typing Us p T) : pat_typing (Us.map (typ_subst Z U)) p (typ_subst Z U T) := by
  induction h with
  | bvar T => exact pat_typing.bvar _
  | wild T => exact pat_typing.wild _
  | unit => exact pat_typing.unit
  | pair _ _ ih1 ih2 => rw [List.map_append]; exact pat_typing.pair ih1 ih2
  | inj1 _ ih => exact pat_typing.inj1 ih
  | inj2 _ ih => exact pat_typing.inj2 ih

/-- Type substitution preserves typing. -/
theorem typing_typ_subst (typ_exn_fresh : typ_fv typ_exn = ∅) {F : env sch} {P : phi}
    {Z : Atom} {U : typ} {E : env sch} {t : trm} {T : typ} (hE : Z ∉ env_fv E)
    (hP : Z ∉ phi_fv P) (hU : type U) (h : typing typ_exn (E & F) P t T) :
    typing typ_exn (E & map (sch_subst Z U) F) P t (typ_subst Z U T) := by
  have hexn : typ_subst Z U typ_exn = typ_exn := typ_subst_fresh U (by simp [typ_exn_fresh])
  generalize hG : E & F = G at h
  induction h generalizing F with
  | @var G P x M Us hok hP' hb hUs hM =>
    subst hG
    rw [sch_subst_open M Us hU]
    refine typing.var (ok_concat_map _ hok) hP' ?_ (typ_subst_type_list hU hUs)
      (sch_subst_type hU hM)
    rcases binds_concat_inv hb with hb | ⟨hx, hb⟩
    · exact binds_concat_right E (binds_map _ hb)
    · rw [sch_subst_fresh U (fv_in_values_binds sch_fv hb hE)]
      exact binds_concat_left _ hb (by rwa [dom_map])
  | @abs G P U' T t1 L hU' _ ih =>
    subst hG
    exact typing.abs L (typ_subst_type hU hU') fun x hx => ih x hx (F := F & x ~ ⟨0, U'⟩) hP rfl
  | @fix G P U' T t1 L hU' _ ih =>
    subst hG
    exact typing.fix L (typ_subst_type hU hU') fun f x hfx =>
      ih f x hfx (F := F & f ~ ⟨0, .arrow U' T⟩ & x ~ ⟨0, U'⟩) hP rfl
  | @«let» M G P T2 t1 t2 L1 L2 hv hM _ _ ih1 ih2 =>
    subst hG
    refine typing.let (M := sch_subst Z U M) (L1 ∪ {Z}) L2 hv (sch_subst_type hU hM)
      (fun Xs hXs => ?_) (fun x hx => ih2 x hx (F := F & x ~ M) hP rfl)
    rw [hpow_sch_eq, ← sch_subst_open_vars M (fresh_single_notin (fresh_union_r2 hXs)) hU]
    exact ih1 Xs (fresh_union_r1 hXs) hP rfl
  | @«match» T' Us G P R t1 b t2 p L _ hp _ _ ih1 ihb ih2 =>
    subst hG
    refine typing.match (T := typ_subst Z U T') (Us := Us.map (typ_subst Z U)) L (ih1 hP rfl)
      (pat_typing_typ_subst hp) (fun xs hxs => ?_) (ih2 hP rfl)
    rw [factorize_map Z U (pat_typing_arity_elim hp hxs), ← concat_assoc, ← map_concat]
    exact ihb xs hxs (F := F & singles xs (Us.map (sch.mk 0))) hP (concat_assoc _ _ _)
  | app _ _ ih1 ih2 => subst hG; exact typing.app (ih1 hP rfl) (ih2 hP rfl)
  | unit hok hP' => subst hG; exact typing.unit (ok_concat_map _ hok) hP'
  | nat hok hP' => subst hG; exact typing.nat (ok_concat_map _ hok) hP'
  | add hok hP' => subst hG; exact typing.add (ok_concat_map _ hok) hP'
  | pair _ _ ih1 ih2 => subst hG; exact typing.pair (ih1 hP rfl) (ih2 hP rfl)
  | inj1 hT _ ih => subst hG; exact typing.inj1 (typ_subst_type hU hT) (ih hP rfl)
  | inj2 hT _ ih => subst hG; exact typing.inj2 (typ_subst_type hU hT) (ih hP rfl)
  | @loc G P l T hok hP' hb =>
    subst hG
    simp only [typ_subst]
    rw [typ_subst_fresh U (fv_in_values_binds typ_fv hb hP)]
    exact typing.loc (ok_concat_map _ hok) hP' hb
  | ref _ ih => subst hG; exact typing.ref (ih hP rfl)
  | get _ ih => subst hG; exact typing.get (ih hP rfl)
  | set _ _ ih1 ih2 => subst hG; exact typing.set (ih1 hP rfl) (ih2 hP rfl)
  | raise hT _ ih =>
    subst hG
    have := ih hP rfl
    rw [hexn] at this
    exact typing.raise (typ_subst_type hU hT) this
  | «catch» _ _ ih1 ih2 =>
    subst hG
    have := ih1 hP rfl
    simp only [typ_subst] at this
    rw [hexn] at this
    exact typing.catch this (ih2 hP rfl)

/-- Iterated type substitution preserves typing. -/
theorem typing_typ_substs (typ_exn_fresh : typ_fv typ_exn = ∅) :
    ∀ {Zs : List Atom} {Us : List typ} {E : env sch} {P : phi} {t : trm} {T : typ},
      fresh_names (env_fv E ∪ phi_fv P) Zs.length Zs → types Zs.length Us →
      typing typ_exn E P t T → typing typ_exn E P t (typ_substs Zs Us T)
  | [], _, _, _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, _, _, _, h => h
  | Z :: Zs, U :: Us, E, P, t, T, hf, hU, h => by
    obtain ⟨hZ, _, hf'⟩ := fresh_cons_inv hf
    simp only [Finset.mem_union, not_or] at hZ
    simp only [typ_substs]
    exact typing_typ_substs typ_exn_fresh hf'
      ⟨by simpa using hU.1, fun V hV => hU.2 V (List.mem_cons_of_mem _ hV)⟩
      (typing_typ_subst typ_exn_fresh (F := []) hZ.1 hZ.2 (hU.2 U List.mem_cons_self) h)

/-- A term typed on fresh instances of a scheme has every instance of it. -/
theorem has_scheme_from_vars (typ_exn_fresh : typ_fv typ_exn = ∅) {L : Finset Atom}
    {E : env sch} {P : phi} {t : trm} {M : sch} (h : has_scheme_vars typ_exn L E P t M) :
    has_scheme typ_exn E P t M := by
  intro Vs hVs
  obtain ⟨Xs, hXs⟩ :=
    exists_fresh_names (L ∪ (typ_fv M.type ∪ typ_fv_list Vs) ∪ (env_fv E ∪ phi_fv P)) M.arity
  have hlen : M.arity = Xs.length := fresh_length hXs
  have hVs' : types Xs.length Vs := hlen ▸ hVs
  have hXs' : fresh_names (L ∪ (typ_fv M.type ∪ typ_fv_list Vs) ∪ (env_fv E ∪ phi_fv P))
      Xs.length Xs := hlen ▸ hXs
  simp only [sch_open]
  rw [typ_substs_intro (fresh_union_r2 (fresh_union_r1 hXs')) hVs']
  exact typing_typ_substs typ_exn_fresh (fresh_union_r2 hXs') hVs'
    (h Xs (fresh_union_r1 (fresh_union_r1 hXs)))

/-- A term of type `T` has the scheme `∀ (no variable). T`. -/
theorem has_scheme_from_typ {E : env sch} {P : phi} {t : trm} {T : typ}
    (h : typing typ_exn E P t T) : has_scheme typ_exn E P t ⟨0, T⟩ := by
  intro Vs _
  show typing typ_exn E P t (typ_open T Vs)
  rw [← typ_open_type Vs (typing_regular h).2.2.2]
  exact h

/-- Typing is preserved by weakening. -/
theorem typing_weaken {G E F : env sch} {P : phi} {t : trm} {T : typ}
    (h : typing typ_exn (E & G) P t T) (hok : ok (E & F & G)) :
    typing typ_exn (E & F & G) P t T := by
  generalize hH : E & G = H at h
  induction h generalizing G with
  | var _ hP hb hUs hM => subst hH; exact typing.var hok hP (binds_weaken hb hok) hUs hM
  | @abs H P U T t1 L hU _ ih =>
    subst hH
    refine typing.abs (L ∪ dom (E & F & G)) hU fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (G := G & x ~ ⟨0, U⟩) (ok_push hok hx.2) rfl
  | @fix H P U T t1 L hU _ ih =>
    subst hH
    refine typing.fix (L ∪ dom (E & F & G)) hU fun f x hfx => ?_
    obtain ⟨_, hnd, hout⟩ := fresh_union_r2 hfx
    have hx : x ∉ dom (E & F & G) := hout x (by simp)
    have hf : f ∉ dom (E & F & G) := hout f (by simp)
    have hxf : x ≠ f := by simpa using hnd
    refine ih f x (fresh_union_r1 hfx) (G := G & f ~ ⟨0, .arrow U T⟩ & x ~ ⟨0, U⟩)
      (ok_push (ok_push hok hf) ?_) rfl
    show x ∉ dom (E & F & G & f ~ (⟨0, .arrow U T⟩ : sch))
    rw [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hx, hxf⟩
  | @«let» M H P T2 t1 t2 L1 L2 hv hM _ _ ih1 ih2 =>
    subst hH
    refine typing.let L1 (L2 ∪ dom (E & F & G)) hv hM (fun Xs hXs => ih1 Xs hXs hok rfl)
      fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih2 x hx.1 (G := G & x ~ M) (ok_push hok hx.2) rfl
  | @«match» T' Us H P R t1 b t2 p L _ hp _ _ ih1 ihb ih2 =>
    subst hH
    refine typing.match (L ∪ dom (E & F & G)) (ih1 hok rfl) hp (fun xs hxs => ?_) (ih2 hok rfl)
    have hok' : ok (E & F & (G & singles xs (Us.map (sch.mk 0)))) := by
      rw [concat_assoc]
      exact ok_singles hok (fresh_union_r2 hxs)
        (by rw [List.length_map]; exact pat_typing_arity_elim hp hxs)
    rw [← concat_assoc]
    exact ihb xs (fresh_union_r1 hxs) hok' (concat_assoc _ _ _)
  | app _ _ ih1 ih2 => subst hH; exact typing.app (ih1 hok rfl) (ih2 hok rfl)
  | unit _ hP => subst hH; exact typing.unit hok hP
  | nat _ hP => subst hH; exact typing.nat hok hP
  | add _ hP => subst hH; exact typing.add hok hP
  | pair _ _ ih1 ih2 => subst hH; exact typing.pair (ih1 hok rfl) (ih2 hok rfl)
  | inj1 hT _ ih => subst hH; exact typing.inj1 hT (ih hok rfl)
  | inj2 hT _ ih => subst hH; exact typing.inj2 hT (ih hok rfl)
  | loc _ hP hb => subst hH; exact typing.loc hok hP hb
  | ref _ ih => subst hH; exact typing.ref (ih hok rfl)
  | get _ ih => subst hH; exact typing.get (ih hok rfl)
  | set _ _ ih1 ih2 => subst hH; exact typing.set (ih1 hok rfl) (ih2 hok rfl)
  | raise hT _ ih => subst hH; exact typing.raise hT (ih hok rfl)
  | «catch» _ _ ih1 ih2 => subst hH; exact typing.catch (ih1 hok rfl) (ih2 hok rfl)

/-- Values are preserved by term substitution of a value. -/
theorem value_fv {z : Atom} {u t : trm} (hu : value u) (ht : value t) :
    value (trm_subst z u t) := by
  induction ht with
  | abs h => exact value.abs (subst_term (value_regular hu) h)
  | fix h => exact value.fix (subst_term (value_regular hu) h)
  | nat n => exact value.nat n
  | add => exact value.add
  | add_1 n => exact value.add_1 n
  | pair _ _ ih1 ih2 => exact value.pair ih1 ih2
  | inj1 _ ih => exact value.inj1 ih
  | inj2 _ ih => exact value.inj2 ih
  | unit => exact value.unit
  | loc l => exact value.loc l

/-- Typing is preserved by an extension of the store typing (gap 1: Arthur's proof ends in
`Admitted`). -/
theorem typing_stability {P : phi} {E : env sch} {P' : phi} {t : trm} {T : typ}
    (h : typing typ_exn E P t T) (hext : «extends» P P') (hP' : phi_ok P') :
    typing typ_exn E P' t T := by
  induction h with
  | var hok _ hb hUs hM => exact typing.var hok hP' hb hUs hM
  | abs L hU _ ih => exact typing.abs L hU fun x hx => ih x hx hext
  | fix L hU _ ih => exact typing.fix L hU fun f x hfx => ih f x hfx hext
  | «let» L1 L2 hv hM _ _ ih1 ih2 =>
    exact typing.let L1 L2 hv hM (fun Xs hXs => ih1 Xs hXs hext) fun x hx => ih2 x hx hext
  | «match» L _ hp _ _ ih1 ihb ih2 =>
    exact typing.match L (ih1 hext) hp (fun xs hxs => ihb xs hxs hext) (ih2 hext)
  | app _ _ ih1 ih2 => exact typing.app (ih1 hext) (ih2 hext)
  | unit hok _ => exact typing.unit hok hP'
  | nat hok _ => exact typing.nat hok hP'
  | add hok _ => exact typing.add hok hP'
  | pair _ _ ih1 ih2 => exact typing.pair (ih1 hext) (ih2 hext)
  | inj1 hT _ ih => exact typing.inj1 hT (ih hext)
  | inj2 hT _ ih => exact typing.inj2 hT (ih hext)
  | loc hok _ hb => exact typing.loc hok hP' (hext _ _ hb)
  | ref _ ih => exact typing.ref (ih hext)
  | get _ ih => exact typing.get (ih hext)
  | set _ _ ih1 ih2 => exact typing.set (ih1 hext) (ih2 hext)
  | raise hT _ ih => exact typing.raise hT (ih hext)
  | «catch» _ _ ih1 ih2 => exact typing.catch (ih1 hext) (ih2 hext)

/-- Typing is preserved by substitution of a value that has the scheme of the name. -/
theorem typing_trm_subst {F : env sch} {M : sch} {E : env sch} {P : phi} {t : trm} {T : typ}
    {z : Atom} {u : trm} (h : typing typ_exn (E & z ~ M & F) P t T)
    (hu : has_scheme typ_exn E P u M) (hvu : value u) :
    typing typ_exn (E & F) P (trm_subst z u t) T := by
  have hlu : lc u := value_regular hvu
  generalize hG : E & z ~ M & F = G at h
  induction h generalizing F with
  | @var G P x M' Us hok hP hb hUs hM' =>
    subst hG
    by_cases hx : x = z
    · subst hx
      cases binds_functional hb (binds_mid hok)
      simp only [trm_subst, ↓reduceIte]
      exact typing_weaken (E := E) (F := F) (G := []) (hu Us hUs) (ok_remove (E := E) (F := F) hok)
    · simp only [trm_subst, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) hP (by unfold binds; rw [← get_remove hx]; exact hb) hUs hM'
  | @abs G P U T t1 L hU _ ih =>
    subst hG
    refine typing.abs (L ∪ {z}) hU fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [subst_open_vars t1 (by simpa [eq_comm] using hx.2) hlu]
    exact ih x hx.1 (F := F & x ~ ⟨0, U⟩) hu rfl
  | @fix G P U T t1 L hU _ ih =>
    subst hG
    refine typing.fix (L ∪ {z}) hU fun f x hfx => ?_
    rw [subst_open_vars t1 (fresh_single_notin (fresh_union_r2 hfx)) hlu]
    exact ih f x (fresh_union_r1 hfx) (F := F & f ~ ⟨0, .arrow U T⟩ & x ~ ⟨0, U⟩) hu rfl
  | @«let» M' G P T2 t1 t2 L1 L2 hv hM' _ _ ih1 ih2 =>
    subst hG
    refine typing.let L1 (L2 ∪ {z}) (value_fv hvu hv) hM' (fun Xs hXs => ih1 Xs hXs hu rfl)
      fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [subst_open_vars t2 (by simpa [eq_comm] using hx.2) hlu]
    exact ih2 x hx.1 (F := F & x ~ M') hu rfl
  | @«match» T' Us G P R t1 b t2 p L _ hp _ _ ih1 ihb ih2 =>
    subst hG
    refine typing.match (L ∪ {z}) (ih1 hu rfl) hp (fun xs hxs => ?_) (ih2 hu rfl)
    rw [subst_open_vars b (fresh_single_notin (fresh_union_r2 hxs)) hlu, ← concat_assoc]
    exact ihb xs (fresh_union_r1 hxs) (F := F & singles xs (Us.map (sch.mk 0))) hu
      (concat_assoc _ _ _)
  | app _ _ ih1 ih2 => subst hG; exact typing.app (ih1 hu rfl) (ih2 hu rfl)
  | unit hok hP => subst hG; exact typing.unit (ok_remove hok) hP
  | nat hok hP => subst hG; exact typing.nat (ok_remove hok) hP
  | add hok hP => subst hG; exact typing.add (ok_remove hok) hP
  | pair _ _ ih1 ih2 => subst hG; exact typing.pair (ih1 hu rfl) (ih2 hu rfl)
  | inj1 hT _ ih => subst hG; exact typing.inj1 hT (ih hu rfl)
  | inj2 hT _ ih => subst hG; exact typing.inj2 hT (ih hu rfl)
  | loc hok hP hb => subst hG; exact typing.loc (ok_remove hok) hP hb
  | ref _ ih => subst hG; exact typing.ref (ih hu rfl)
  | get _ ih => subst hG; exact typing.get (ih hu rfl)
  | set _ _ ih1 ih2 => subst hG; exact typing.set (ih1 hu rfl) (ih2 hu rfl)
  | raise hT _ ih => subst hG; exact typing.raise hT (ih hu rfl)
  | «catch» _ _ ih1 ih2 => subst hG; exact typing.catch (ih1 hu rfl) (ih2 hu rfl)

/-- Typing is preserved by iterated substitution of values. -/
theorem typing_trm_substs {Us : List typ} {E : env sch} {P : phi} {xs : List Atom}
    {ts : List trm} {t : trm} {T : typ} (hl : xs.length = ts.length)
    (hts : typings typ_exn E P ts Us)
    (ht : typing typ_exn (E & singles xs (Us.map (sch.mk 0))) P t T)
    (hv : ∀ v ∈ ts, value v) : typing typ_exn E P (substs xs ts t) T := by
  induction xs generalizing Us ts t with
  | nil =>
    match ts, hl with
    | [], _ =>
      cases hts
      exact ht
  | cons x xs ih =>
    match ts, hl, hts, hv with
    | t0 :: ts, hl, hts, hv =>
      cases hts with
      | @cons _ Us _ U hts' ht0 =>
        have h' : typing typ_exn (E & singles xs (Us.map (sch.mk 0)) & x ~ ⟨0, U⟩) P t T := ht
        have hok : ok (E & singles xs (Us.map (sch.mk 0))) := (ok_push_inv (typing_regular h').1).1
        simp only [substs]
        exact ih (by simpa using hl) hts'
          (typing_trm_subst (F := []) h' (has_scheme_from_typ (typing_weaken (G := []) ht0 hok))
            (hv t0 List.mem_cons_self))
          (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))

/-- The terms a pattern match returns have the types the pattern typing assigns. -/
theorem typing_pattern_match : ∀ {p : pat} {t : trm} {T : typ} {E : env sch} {P : phi}
    {ts : List trm} {Us : List typ}, pat_match p t = some ts → typing typ_exn E P t T →
    pat_typing Us p T → typings typ_exn E P ts Us
  | .bvar, _, _, _, _, _, _, hm, ht, hp => by
    cases hp
    simp only [pat_match, Option.some.injEq] at hm
    subst hm
    exact typings.cons typings.nil ht
  | .wild, _, _, _, _, _, _, hm, _, hp => by
    cases hp
    simp only [pat_match, Option.some.injEq] at hm
    subst hm
    exact typings.nil
  | .unit, t, _, _, _, _, _, hm, _, hp => by
    cases hp
    cases t <;> simp only [pat_match, Option.some.injEq, reduceCtorEq] at hm
    subst hm
    exact typings.nil
  | .pair p1 p2, t, _, _, _, _, _, hm, ht, hp => by
    cases hp with
    | pair hp1 hp2 =>
      cases t <;> simp only [pat_match, reduceCtorEq] at hm
      rename_i t1 t2
      cases ht with
      | pair ht1 ht2 =>
        cases h1 : pat_match p1 t1 <;> cases h2 : pat_match p2 t2 <;>
          simp only [h1, h2, reduceCtorEq, Option.some.injEq] at hm
        subst hm
        exact typings_concat (typing_pattern_match h1 ht1 hp1) (typing_pattern_match h2 ht2 hp2)
  | .inj1 p1, t, _, _, _, _, _, hm, ht, hp => by
    cases hp with
    | inj1 hp1 =>
      cases t <;> simp only [pat_match, reduceCtorEq] at hm
      cases ht with
      | inj1 _ ht1 => exact typing_pattern_match (p := p1) hm ht1 hp1
  | .inj2 p1, t, _, _, _, _, _, hm, ht, hp => by
    cases hp with
    | inj2 hp1 =>
      cases t <;> simp only [pat_match, reduceCtorEq] at hm
      cases ht with
      | inj2 _ ht1 => exact typing_pattern_match (p := p1) hm ht1 hp1

/-- Pattern matching a value returns values. -/
theorem pattern_match_values : ∀ {p : pat} {t : trm} {ts : List trm},
    pat_match p t = some ts → value t → ∀ v ∈ ts, value v
  | .bvar, _, _, hm, hv => by
    simp only [pat_match, Option.some.injEq] at hm
    subst hm
    simpa using hv
  | .wild, _, _, hm, _ => by
    simp only [pat_match, Option.some.injEq] at hm
    subst hm
    simp
  | .unit, t, _, hm, _ => by
    cases t <;> simp only [pat_match, Option.some.injEq, reduceCtorEq] at hm
    subst hm
    simp
  | .pair p1 p2, t, _, hm, hv => by
    cases t <;> simp only [pat_match, reduceCtorEq] at hm
    rename_i t1 t2
    cases hv with
    | pair hv1 hv2 =>
      cases h1 : pat_match p1 t1 <;> cases h2 : pat_match p2 t2 <;>
        simp only [h1, h2, reduceCtorEq, Option.some.injEq] at hm
      subst hm
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact pattern_match_values h1 hv1 v hv
      · exact pattern_match_values h2 hv2 v hv
  | .inj1 p1, t, _, hm, hv => by
    cases t <;> simp only [pat_match, reduceCtorEq] at hm
    cases hv with
    | inj1 hv1 => exact pattern_match_values (p := p1) hm hv1
  | .inj2 p1, t, _, hm, hv => by
    cases t <;> simp only [pat_match, reduceCtorEq] at hm
    cases hv with
    | inj2 hv1 => exact pattern_match_values (p := p1) hm hv1

/-- `P` is extended by binding a location outside its domain. -/
theorem extends_push {P : phi} {l : loc} {T : typ} (hl : l ∉ dom P) :
    «extends» P (P & l ~ T) :=
  fun _ _ hb => binds_push_neq hb fun e => hl (e ▸ binds_dom hb)

/-- Store typing is preserved by allocating a well-typed term. -/
theorem sto_typing_push {P : phi} {mu : sto} {l : loc} {t : trm} {T : typ}
    (hsto : sto_typing typ_exn P mu) (ht : typing typ_exn [] P t T) (hlmu : l ∉ dom mu)
    (hlP : l ∉ dom P) : sto_typing typ_exn (P & l ~ T) (mu & l ~ t) := by
  obtain ⟨hP, hmu, hdom, hbinds⟩ := hsto
  have hP' : phi_ok (P & l ~ T) := phi_ok.push hP (typing_regular ht).2.2.2
  refine ⟨hP', sto_ok.push hmu (typing_regular ht).2.2.1, fun l0 hl0 => ?_, fun l' T' hb => ?_⟩
  · simp only [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or] at hl0 ⊢
    exact ⟨hdom l0 hl0.1, hl0.2⟩
  · rcases binds_push_inv hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · exact ⟨t, binds_push_eq _ _ _, typing_stability ht (extends_push hlP) hP'⟩
    · obtain ⟨t', hb', ht'⟩ := hbinds l' T' hb
      exact ⟨t', binds_push_neq hb' hne, typing_stability ht' (extends_push hlP) hP'⟩

/-- `fails` returns a term of the exception type. -/
theorem fails_to_exception {E : env sch} {P : phi} {t : trm} {T : typ} {e : trm}
    (hf : fails t e) (h : typing typ_exn E P t T) : typing typ_exn E P e typ_exn := by
  induction h generalizing e with
  | var => cases hf
  | abs => cases hf
  | fix => cases hf
  | «let» L1 _ _ _ _ _ ih1 _ =>
    cases hf with
    | let_1 _ hf1 =>
      obtain ⟨Xs, hXs⟩ := exists_fresh_names L1 _
      exact ih1 Xs hXs hf1
  | «match» _ _ _ _ _ ih1 _ _ =>
    cases hf with
    | mat_1 _ _ hf1 => exact ih1 hf1
  | app _ _ ih1 ih2 =>
    cases hf with
    | app_1 _ hf1 => exact ih1 hf1
    | app_2 _ hf2 => exact ih2 hf2
  | unit => cases hf
  | nat => cases hf
  | add => cases hf
  | pair _ _ ih1 ih2 =>
    cases hf with
    | pair_1 _ hf1 => exact ih1 hf1
    | pair_2 _ hf2 => exact ih2 hf2
  | inj1 _ _ ih =>
    cases hf with
    | inj_1 hf1 => exact ih hf1
  | inj2 _ _ ih =>
    cases hf with
    | inj_2 hf1 => exact ih hf1
  | loc => cases hf
  | ref _ ih =>
    cases hf with
    | ref_1 hf1 => exact ih hf1
  | get _ ih =>
    cases hf with
    | get_1 hf1 => exact ih hf1
  | set _ _ ih1 ih2 =>
    cases hf with
    | set_1 hf1 _ => exact ih1 hf1
    | set_2 _ hf2 => exact ih2 hf2
  | raise _ h1 ih =>
    cases hf with
    | raise_val _ => exact h1
    | raise_1 hf1 => exact ih hf1
  | «catch» => cases hf

/-- A value does not reduce. -/
theorem red_value_false {t : trm} (hv : value t) :
    ∀ {t' : trm} {mu mu' : sto}, red t mu t' mu' → False := by
  induction hv with
  | abs _ => intro _ _ _ hr; cases hr
  | fix _ => intro _ _ _ hr; cases hr
  | nat _ => intro _ _ _ hr; cases hr
  | add => intro _ _ _ hr; cases hr
  | add_1 _ =>
    intro _ _ _ hr
    cases hr with
    | app_1 _ h => cases h
    | app_2 _ h => cases h
  | pair _ _ ih1 ih2 =>
    intro _ _ _ hr
    cases hr with
    | pair_1 _ h => exact ih1 h
    | pair_2 _ h => exact ih2 h
  | inj1 _ ih =>
    intro _ _ _ hr
    cases hr with
    | inj1_1 h => exact ih h
  | inj2 _ ih =>
    intro _ _ _ hr
    cases hr with
    | inj2_1 h => exact ih h
  | unit => intro _ _ _ hr; cases hr
  | loc _ => intro _ _ _ hr; cases hr

/-- Preservation: a step of a closed well-typed configuration preserves the type, under an
extension of the store typing that types the new store. -/
theorem preservation_result (typ_exn_fresh : typ_fv typ_exn = ∅) : preservation typ_exn := by
  intro P t t' mu mu' T h hred hsto
  generalize hE : ([] : env sch) = E at h
  induction h generalizing t' mu mu' with
  | var => cases hred
  | abs => cases hred
  | fix => cases hred
  | @«let» M E P T2 t1 t2 L1 L2 hv hM h1 h2 _ _ =>
    subst hE
    cases hred with
    | «let» _ _ _ =>
      refine ⟨P, fun _ _ hb => hb, ?_, hsto⟩
      obtain ⟨x, hx⟩ := exists_fresh (L2 ∪ (trm_fv t2 ∪ trm_fv t1))
      simp only [Finset.mem_union, not_or] at hx
      rw [substs_intro (xs := [x]) (fresh_one (by simpa using hx.2))
        ⟨rfl, by simpa using value_regular hv⟩]
      exact typing_trm_subst (F := []) (h2 x hx.1) (has_scheme_from_vars typ_exn_fresh h1) hv
  | @«match» T' Us E P R t1 b t2 p L h1 hp hb h2 ih1 _ _ =>
    subst hE
    cases hred with
    | @match_some ts _ _ _ _ _ _ hv _ _ hm =>
      refine ⟨P, fun _ _ hb => hb, ?_, hsto⟩
      obtain ⟨hlen, hts⟩ := pat_match_terms hm (value_regular hv)
      obtain ⟨xs, hxs⟩ := exists_fresh_names (L ∪ (trm_fv b ∪ trm_fv_list ts)) (pat_arity p)
      have hxl : pat_arity p = xs.length := fresh_length hxs
      rw [substs_intro (xs := xs) (hxl ▸ fresh_union_r2 hxs) ⟨hxl ▸ hlen, hts⟩]
      exact typing_trm_substs (Us := Us) (by rw [← hxl, hlen]) (typing_pattern_match hm h1 hp)
        (hb xs (fresh_union_r1 hxs)) (pattern_match_values hm hv)
    | match_none => exact ⟨P, fun _ _ hb => hb, h2, hsto⟩
    | mat_1 _ _ hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih1 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.match L ht1' hp
        (fun xs hxs => typing_stability (hb xs hxs) hext hsto'.1)
        (typing_stability h2 hext hsto'.1), hsto'⟩
  | @app E P S T t1 t2 h1 h2 ih1 ih2 =>
    subst hE
    cases hred with
    | @beta _ t0 _ _ _ hv =>
      refine ⟨P, fun _ _ hb => hb, ?_, hsto⟩
      cases h1 with
      | abs L _ hb =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ (trm_fv t0 ∪ trm_fv t2))
        simp only [Finset.mem_union, not_or] at hx
        rw [substs_intro (xs := [x]) (fresh_one (by simpa using hx.2))
          ⟨rfl, by simpa using value_regular hv⟩]
        exact typing_trm_subst (F := []) (hb x hx.1) (has_scheme_from_typ h2) hv
    | @fix _ t0 _ _ hl hv =>
      refine ⟨P, fun _ _ hb => hb, ?_, hsto⟩
      have h1' := h1
      cases h1 with
      | fix L _ hb =>
        obtain ⟨x, f, hxf⟩ := exists_fresh_two (L ∪ (trm_fv t0 ∪ trm_fv_list [t2, .fix t0]))
        rw [substs_intro (xs := [x, f]) (fresh_union_r2 hxf)
          ⟨rfl, by simp [value_regular hv, hl]⟩]
        exact typing_trm_substs (Us := [S, .arrow S T]) rfl
          (typings.cons (typings.cons typings.nil h1') h2) (hb f x (fresh_union_r1 hxf))
          (by simp [hv, value.fix hl])
    | add _ =>
      refine ⟨P, fun _ _ hb => hb, ?_, hsto⟩
      cases h1 with
      | app ha _ =>
        cases ha
        exact typing.nat ok.nil hsto.1
    | app_1 _ hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih1 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.app ht1' (typing_stability h2 hext hsto'.1), hsto'⟩
    | app_2 _ hr =>
      obtain ⟨P', hext, ht2', hsto'⟩ := ih2 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.app (typing_stability h1 hext hsto'.1) ht2', hsto'⟩
  | unit => cases hred
  | nat => cases hred
  | add => cases hred
  | pair h1 h2 ih1 ih2 =>
    subst hE
    cases hred with
    | pair_1 _ hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih1 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.pair ht1' (typing_stability h2 hext hsto'.1), hsto'⟩
    | pair_2 _ hr =>
      obtain ⟨P', hext, ht2', hsto'⟩ := ih2 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.pair (typing_stability h1 hext hsto'.1) ht2', hsto'⟩
  | inj1 hT _ ih =>
    subst hE
    cases hred with
    | inj1_1 hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.inj1 hT ht1', hsto'⟩
  | inj2 hT _ ih =>
    subst hE
    cases hred with
    | inj2_1 hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.inj2 hT ht1', hsto'⟩
  | loc => cases hred
  | @ref E P t1 T h1 ih =>
    subst hE
    cases hred with
    | @ref _ _ l _ _ hl =>
      have hlP : l ∉ dom P := hsto.2.2.1 l hl
      have hP' : phi_ok (P & l ~ T) := phi_ok.push hsto.1 (typing_regular h1).2.2.2
      exact ⟨P & l ~ T, extends_push hlP, typing.loc ok.nil hP' (binds_push_eq _ _ _),
        sto_typing_push hsto h1 hl hlP⟩
    | ref_1 hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.ref ht1', hsto'⟩
  | @get E P t1 T h1 ih =>
    subst hE
    cases hred with
    | get _ hb =>
      cases h1 with
      | loc _ _ hbP =>
        obtain ⟨t'', hb'', ht''⟩ := hsto.2.2.2 _ _ hbP
        cases binds_functional hb hb''
        exact ⟨P, fun _ _ hb => hb, ht'', hsto⟩
    | get_1 hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.get ht1', hsto'⟩
  | @set E P t1 t2 T h1 h2 ih1 ih2 =>
    subst hE
    cases hred with
    | @set _ l _ _ hv =>
      cases h1 with
      | loc _ _ hbP =>
        obtain ⟨hP, hmu, hdom, hbinds⟩ := hsto
        refine ⟨P, fun _ _ hb => hb, typing.unit ok.nil hP,
          hP, sto_ok.push hmu (value_regular hv), fun l0 hl0 => ?_, fun l0 T0 hb0 => ?_⟩
        · simp only [dom_concat, dom_single, Finset.mem_union, Finset.mem_singleton, not_or]
            at hl0
          exact hdom l0 hl0.1
        · by_cases hl : l0 = l
          · subst hl
            cases binds_functional hb0 hbP
            exact ⟨t2, binds_push_eq _ _ _, h2⟩
          · obtain ⟨t0, hb0', ht0⟩ := hbinds l0 T0 hb0
            exact ⟨t0, binds_push_neq hb0' hl, ht0⟩
    | set_1 hr _ =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih1 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.set ht1' (typing_stability h2 hext hsto'.1), hsto'⟩
    | set_2 _ hr =>
      obtain ⟨P', hext, ht2', hsto'⟩ := ih2 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.set (typing_stability h1 hext hsto'.1) ht2', hsto'⟩
  | raise hT _ ih =>
    subst hE
    cases hred with
    | raise_1 hr =>
      obtain ⟨P', hext, ht1', hsto'⟩ := ih _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.raise hT ht1', hsto'⟩
  | «catch» h1 h2 _ ih2 =>
    subst hE
    cases hred with
    | catch_val => exact ⟨_, fun _ _ hb => hb, h2, hsto⟩
    | catch_exn _ _ hf => exact ⟨_, fun _ _ hb => hb, typing.app h1 (fails_to_exception hf h2), hsto⟩
    | catch_2 _ hr =>
      obtain ⟨P', hext, ht2', hsto'⟩ := ih2 _ _ _ hr hsto rfl
      exact ⟨P', hext, typing.catch (typing_stability h1 hext hsto'.1) ht2', hsto'⟩

/-- Canonical forms at `nat` (used in the `app` case of progress). -/
theorem value_nat_inv {E : env sch} {P : phi} {t : trm} (hv : value t)
    (h : typing typ_exn E P t .nat) : ∃ n, t = .nat n := by
  cases hv with
  | nat n => exact ⟨n, rfl⟩
  | add_1 n =>
    cases h with
    | app ha _ => cases ha
  | _ => cases h

/-- Canonical forms at `ref T` (used in the `get` and `set` cases of progress). -/
theorem value_ref_inv {E : env sch} {P : phi} {t : trm} {T : typ} (hv : value t)
    (h : typing typ_exn E P t (.ref T)) : ∃ l, t = .loc l := by
  cases hv with
  | loc l => exact ⟨l, rfl⟩
  | add_1 n =>
    cases h with
    | app ha _ => cases ha
  | _ => cases h

/-- Progress: a closed well-typed term under a typed store is a value, raises an exception,
or reduces. -/
theorem progress_result : progress typ_exn := by
  intro P t mu T h hsto
  have hmu : sto_ok mu := hsto.2.1
  generalize hE : ([] : env sch) = E at h
  induction h with
  | var _ _ hb =>
    subst hE
    exact absurd hb binds_empty_inv
  | abs L hU hb => exact Or.inl (value.abs (typing_regular (typing.abs L hU hb)).2.2.1)
  | fix L hU hb => exact Or.inl (value.fix (typing_regular (typing.fix L hU hb)).2.2.1)
  | «let» L1 L2 hv hM h1 h2 =>
    exact Or.inr (Or.inr ⟨_, _, red.let hmu (typing_regular (typing.let L1 L2 hv hM h1 h2)).2.2.1 hv⟩)
  | @«match» T' Us E P R t1 b t2 p L h1 hp hb h2 ih1 _ _ =>
    subst hE
    have hbody : bodys (pat_arity p) b := ⟨L, fun xs hxs => (typing_regular (hb xs hxs)).2.2.1⟩
    have hlc2 : lc t2 := (typing_regular h2).2.2.1
    rcases ih1 hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · cases hm : pat_match p t1 with
      | none => exact Or.inr (Or.inr ⟨_, _, red.match_none hmu hv hbody hlc2 hm⟩)
      | some ts => exact Or.inr (Or.inr ⟨_, _, red.match_some hmu hv hbody hlc2 hm⟩)
    · exact Or.inr (Or.inl ⟨e, fails.mat_1 hbody hlc2 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.mat_1 hlc2 hbody hr⟩)
  | @app E P S T t1 t2 h1 h2 ih1 ih2 =>
    subst hE
    have hlc2 : lc t2 := (typing_regular h2).2.2.1
    rcases ih1 hsto rfl with hv1 | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · rcases ih2 hsto rfl with hv2 | ⟨e, hf⟩ | ⟨t2', mu', hr⟩
      · cases hv1 with
        | abs hl => exact Or.inr (Or.inr ⟨_, _, red.beta hmu hl hv2⟩)
        | fix hl => exact Or.inr (Or.inr ⟨_, _, red.fix hmu hl hv2⟩)
        | add =>
          cases h1
          obtain ⟨n, rfl⟩ := value_nat_inv hv2 h2
          exact Or.inl (value.add_1 n)
        | add_1 n =>
          cases h1 with
          | app ha _ =>
            cases ha
            obtain ⟨m, rfl⟩ := value_nat_inv hv2 h2
            exact Or.inr (Or.inr ⟨_, _, red.add hmu⟩)
        | _ => cases h1
      · exact Or.inr (Or.inl ⟨e, fails.app_2 hv1 hf⟩)
      · exact Or.inr (Or.inr ⟨_, _, red.app_2 hv1 hr⟩)
    · exact Or.inr (Or.inl ⟨e, fails.app_1 hlc2 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.app_1 hlc2 hr⟩)
  | unit => exact Or.inl value.unit
  | nat => exact Or.inl (value.nat _)
  | add => exact Or.inl value.add
  | pair h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 hsto rfl with hv1 | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · rcases ih2 hsto rfl with hv2 | ⟨e, hf⟩ | ⟨t2', mu', hr⟩
      · exact Or.inl (value.pair hv1 hv2)
      · exact Or.inr (Or.inl ⟨e, fails.pair_2 hv1 hf⟩)
      · exact Or.inr (Or.inr ⟨_, _, red.pair_2 hv1 hr⟩)
    · exact Or.inr (Or.inl ⟨e, fails.pair_1 (typing_regular h2).2.2.1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.pair_1 (typing_regular h2).2.2.1 hr⟩)
  | inj1 _ _ ih =>
    subst hE
    rcases ih hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · exact Or.inl (value.inj1 hv)
    · exact Or.inr (Or.inl ⟨e, fails.inj_1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.inj1_1 hr⟩)
  | inj2 _ _ ih =>
    subst hE
    rcases ih hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · exact Or.inl (value.inj2 hv)
    · exact Or.inr (Or.inl ⟨e, fails.inj_2 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.inj2_1 hr⟩)
  | loc => exact Or.inl (value.loc _)
  | ref _ ih =>
    subst hE
    rcases ih hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · exact Or.inr (Or.inr ⟨_, _, red.ref hmu hv (fresh_not_mem (dom mu))⟩)
    · exact Or.inr (Or.inl ⟨e, fails.ref_1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.ref_1 hr⟩)
  | get h1 ih =>
    subst hE
    rcases ih hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · obtain ⟨l, rfl⟩ := value_ref_inv hv h1
      cases h1 with
      | loc _ _ hbP =>
        obtain ⟨t', hb', _⟩ := hsto.2.2.2 _ _ hbP
        exact Or.inr (Or.inr ⟨_, _, red.get hmu hb'⟩)
    · exact Or.inr (Or.inl ⟨e, fails.get_1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.get_1 hr⟩)
  | set h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 hsto rfl with hv1 | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · rcases ih2 hsto rfl with hv2 | ⟨e, hf⟩ | ⟨t2', mu', hr⟩
      · obtain ⟨l, rfl⟩ := value_ref_inv hv1 h1
        exact Or.inr (Or.inr ⟨_, _, red.set hmu hv2⟩)
      · exact Or.inr (Or.inl ⟨e, fails.set_2 hv1 hf⟩)
      · exact Or.inr (Or.inr ⟨_, _, red.set_2 hv1 hr⟩)
    · exact Or.inr (Or.inl ⟨e, fails.set_1 hf (typing_regular h2).2.2.1⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.set_1 hr (typing_regular h2).2.2.1⟩)
  | raise _ _ ih =>
    subst hE
    rcases ih hsto rfl with hv | ⟨e, hf⟩ | ⟨t1', mu', hr⟩
    · exact Or.inr (Or.inl ⟨_, fails.raise_val hv⟩)
    · exact Or.inr (Or.inl ⟨e, fails.raise_1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.raise_1 hr⟩)
  | «catch» h1 _ _ ih2 =>
    subst hE
    have hlc1 : lc _ := (typing_regular h1).2.2.1
    rcases ih2 hsto rfl with hv | ⟨e, hf⟩ | ⟨t2', mu', hr⟩
    · exact Or.inr (Or.inr ⟨_, _, red.catch_val hmu hlc1 hv⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.catch_exn hmu hlc1 hf⟩)
    · exact Or.inr (Or.inr ⟨_, _, red.catch_2 hlc1 hr⟩)

end LN.ML
