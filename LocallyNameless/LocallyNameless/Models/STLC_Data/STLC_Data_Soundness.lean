/-
Safety for the simply-typed λ-calculus with datatypes: weakening, substitution, iterated
substitution, typing of pattern matching, and the type-soundness results. Arthur's counterpart
is `ln/STLC_Data_Soundness.v` (Charguéraud, July 2007).

| # | Arthur (Rocq)          | Lean                   | Statement |
| - | ---------------------- | ---------------------- | --------- |
| 1 | `typing_weaken`        | `typing_weaken`        | E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T |
| 2 | `typing_subst`         | `typing_subst`         | E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z ~> u] t : T |
| 3 | `typing_substs`        | `typing_substs`        | \|xs\| = \|ts\| ∧ E ⊢ ts : Us ∧ E, xs : Us ⊢ t : T ⇒ E ⊢ substs xs ts t : T |
| 4 | `typing_pattern_match` | `typing_pattern_match` | pat_match p t = some ts ∧ E ⊢ t : T ∧ Us ⊢ p : T ⇒ E ⊢ ts : Us (Arthur writes the equation as `Some ts = pat_match p t`) |
| 5 | `preservation_result`  | `preservation_result`  | `preservation` |
| 6 | `progress_result`      | `progress_result`      | `progress` |

Extra theorem: `ok_iter_push` (HOIST section), used by the `match` case of `typing_weaken`.
-/
import LocallyNameless.Models.STLC_Data.STLC_Data_Infrastructure

namespace LN.STLC_Data

open trm

/-! ## HOIST: to LibEnv.lean -/

/-- Pushing distinct names absent from `dom E` keeps `E` well formed. -/
theorem ok_iter_push {A : Type} : ∀ {E : env A} {xs : List Atom} {vs : List A},
    ok E → xs.Nodup → (∀ x ∈ xs, x ∉ dom E) → ok (E & iter_push xs vs)
  | _, [], _, hE, _, _ => by simpa [iter_push] using hE
  | _, _ :: _, [], hE, _, _ => by simpa [iter_push] using hE
  | _, x :: _, _ :: _, hE, hnd, hout => by
    rw [iter_push_cons]
    rw [List.nodup_cons] at hnd
    refine ok_iter_push (ok_push hE (hout x (List.mem_cons_self ..))) hnd.2 fun y hy => ?_
    simp only [concat_single, dom_cons, Finset.mem_insert, not_or]
    exact ⟨fun e => hnd.1 (e ▸ hy), hout y (List.mem_cons_of_mem _ hy)⟩

/-! ## Proofs -/

/-- Typing is preserved by weakening. -/
theorem typing_weaken {E F G : env typ} {t : trm} {T : typ}
    (h : typing (E & G) t T) (hok : ok (E & F & G)) : typing (E & F & G) t T := by
  generalize hE' : E & G = E' at h
  induction h generalizing G with
  | var _ hb =>
    subst hE'
    exact typing.var hok (binds_weaken hb hok)
  | @abs E' U T t L _ ih =>
    subst hE'
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    exact ih x h1 (G := G & x ~ U) (ok_push hok (fresh_names_one.1 h2)) rfl
  | @fix E' U T t L _ ih =>
    subst hE'
    refine typing.fix (L ∪ dom (E & F & G)) fun x f hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    obtain ⟨hxE, hfE, hxf⟩ := fresh_names_two.1 h2
    have hok' : ok (E & F & G & f ~ typ.arrow U T & x ~ U) := by
      refine ok_push (ok_push hok hfE) ?_
      simp only [concat_single, dom_cons, Finset.mem_insert, not_or]
      exact ⟨hxf, hxE⟩
    exact ih x f h1 (G := G & f ~ typ.arrow U T & x ~ U) hok' rfl
  | @«match» T Us L R E' t1 p e t2 _ hp _ _ ih1 ihe ih2 =>
    subst hE'
    refine typing.match (L ∪ dom (E & F & G)) (ih1 hok rfl) hp (fun xs hxs => ?_) (ih2 hok rfl)
    obtain ⟨h1, h2⟩ := fresh_names_union hxs
    have hok' : ok (E & F & (G & iter_push xs Us)) := by
      rw [concat_assoc]
      exact ok_iter_push hok h2.2.1 h2.2.2
    have K := ihe xs h1 (G := G & iter_push xs Us) hok' (concat_assoc _ _ _)
    rwa [concat_assoc] at K
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hok rfl) (ih2 hok rfl)
  | unit _ =>
    subst hE'
    exact typing.unit hok
  | pair _ _ ih1 ih2 =>
    subst hE'
    exact typing.pair (ih1 hok rfl) (ih2 hok rfl)
  | inj1 _ ih =>
    subst hE'
    exact typing.inj1 (ih hok rfl)
  | inj2 _ ih =>
    subst hE'
    exact typing.inj2 (ih hok rfl)

/-- Typing is preserved by substitution. -/
theorem typing_subst {E F : env typ} {t : trm} {T : typ} {z : Atom} {u : trm} {U : typ}
    (h : typing (E & z ~ U & F) t T) (hu : typing E u U) : typing (E & F) (subst z u t) T := by
  have hlc := (typing_regular hu).2
  generalize hE' : E & z ~ U & F = E' at h
  induction h generalizing F with
  | @var E' x T hok hb =>
    subst hE'
    by_cases hx : x = z
    · subst hx
      cases binds_functional hb (binds_mid hok)
      simp only [subst, ↓reduceIte]
      exact typing_weaken (E := E) (F := F) (G := []) hu (ok_remove (E := E) (F := F) hok)
    · simp only [subst, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) (by unfold binds; rw [← get_remove hx]; exact hb)
  | @abs E' U' T t L _ ih =>
    subst hE'
    refine typing.abs (L ∪ {z}) fun x hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    rw [subst_open_vars t h2 hlc]
    exact ih x h1 (F := F & x ~ U') rfl
  | @fix E' U' T t L _ ih =>
    subst hE'
    refine typing.fix (L ∪ {z}) fun x f hx => ?_
    obtain ⟨h1, h2⟩ := fresh_names_union hx
    rw [subst_open_vars t h2 hlc]
    exact ih x f h1 (F := F & f ~ typ.arrow U' T & x ~ U') rfl
  | @«match» T Us L R E' t1 p e t2 _ hp _ _ ih1 ihe ih2 =>
    subst hE'
    refine typing.match (L ∪ {z}) (ih1 rfl) hp (fun xs hxs => ?_) (ih2 rfl)
    obtain ⟨h1, h2⟩ := fresh_names_union hxs
    rw [subst_open_vars e h2 hlc]
    have K := ihe xs h1 (F := F & iter_push xs Us) (concat_assoc _ _ _)
    rwa [concat_assoc] at K
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 rfl) (ih2 rfl)
  | unit hok =>
    subst hE'
    exact typing.unit (ok_remove hok)
  | pair _ _ ih1 ih2 =>
    subst hE'
    exact typing.pair (ih1 rfl) (ih2 rfl)
  | inj1 _ ih =>
    subst hE'
    exact typing.inj1 (ih rfl)
  | inj2 _ ih =>
    subst hE'
    exact typing.inj2 (ih rfl)

/-- Typing is preserved by iterated substitution. -/
theorem typing_substs : ∀ (xs : List Atom) {Us : List typ} {E : env typ} {ts : List trm}
    {t : trm} {T : typ}, xs.length = ts.length → typings E ts Us →
    typing (E & iter_push xs Us) t T → typing E (substs xs ts t) T
  | [], _, E, ts, t, T, _, _, h => by
    have h' : typing E t T := by simpa [iter_push] using h
    cases ts <;> exact h'
  | _ :: _, _, _, [], _, _, hl, _, _ => by simp at hl
  | x :: xs, _, E, t0 :: ts, t, _, hl, hts, h => by
    cases hts with
    | @cons _ Us _ U hts ht0 =>
      rw [iter_push_cons] at h
      exact typing_substs xs (by simpa using hl) hts (typing_subst (F := iter_push xs Us) h ht0)

/-- Typing the result of pattern matching. -/
theorem typing_pattern_match {p : pat} {t : trm} {T : typ} {E : env typ} {ts : List trm}
    {Us : List typ} (h : pat_match p t = some ts) (ht : typing E t T) (hp : pat_typing Us p T) :
    typings E ts Us := by
  induction hp generalizing t ts with
  | bvar T =>
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact typings.cons typings.nil ht
  | wild T =>
    simp only [pat_match, Option.some.injEq] at h
    subst h
    exact typings.nil
  | unit =>
    cases t <;> simp only [pat_match, Option.some.injEq, reduceCtorEq] at h
    subst h
    exact typings.nil
  | @pair p1 p2 T1 T2 Us1 Us2 _ _ ih1 ih2 =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    rename_i t1 t2
    cases ht with
    | pair h1 h2 =>
      cases e1 : pat_match p1 t1 <;> cases e2 : pat_match p2 t2 <;>
        simp only [e1, e2, reduceCtorEq, Option.some.injEq] at h
      subst h
      exact typings_concat (ih1 e1 h1) (ih2 e2 h2)
  | inj1 _ ih =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj1 h1 => exact ih h h1
  | inj2 _ ih =>
    cases t <;> simp only [pat_match, reduceCtorEq] at h
    cases ht with
    | inj2 h1 => exact ih h h1

/-- Preservation: typing is preserved by reduction. -/
theorem preservation_result : preservation := by
  intro E t t' T h hs
  induction h generalizing t' with
  | var _ _ => cases hs
  | abs _ _ _ => cases hs
  | fix _ _ _ => cases hs
  | @«match» T Us L R E t1 p e t2 h1 hp he h2 ih1 _ _ =>
    cases hs with
    | @match_some ts _ _ _ _ hv _ _ hm =>
      have K := pat_match_terms p hm (value_regular hv)
      obtain ⟨xs, hxs⟩ := exists_fresh_names (L ∪ (fv e ∪ fv_list ts)) (pat_arity p)
      obtain ⟨hx1, hx2⟩ := fresh_names_union hxs
      rw [substs_intro xs e ts hx2 K]
      exact typing_substs xs (hxs.1.trans K.1.symm) (typing_pattern_match hm h1 hp) (he xs hx1)
    | match_none _ _ _ _ => exact h2
    | match_t1 hs1 _ _ => exact typing.match L (ih1 _ hs1) hp he h2
  | @app S T E t1 t2 h1 h2 ih1 ih2 =>
    cases hs with
    | @beta t0 _ _ hv =>
      cases h1 with
      | abs L hL =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ (fv t0 ∪ fv t2))
        have hx' : fresh_names (L ∪ (fv t0 ∪ fv_list [t2])) 1 [x] :=
          fresh_names_one.2 (by simpa using hx)
        obtain ⟨hx1, hx2⟩ := fresh_names_union hx'
        rw [substs_intro [x] t0 [t2] hx2 ⟨rfl, by simp [value_regular hv]⟩]
        exact typing_subst (F := []) (hL x hx1) h2
    | @fix t0 _ hl hv =>
      have h1' := h1
      cases h1 with
      | fix L hL =>
        obtain ⟨x, f, hxf⟩ :=
          exists_fresh_names_two (L ∪ (fv t0 ∪ fv_list [t2, fix t0]) ∪ dom E)
        obtain ⟨hxf12, hxf3⟩ := fresh_names_union hxf
        obtain ⟨hxf1, hxf2⟩ := fresh_names_union hxf12
        obtain ⟨_, hfE, _⟩ := fresh_names_two.1 hxf3
        rw [substs_intro [x, f] t0 [t2, fix t0] hxf2 ⟨rfl, by simp [value_regular hv, hl]⟩]
        have h2' : typing (E & f ~ typ.arrow S T) t2 S :=
          typing_weaken (E := E) (F := f ~ typ.arrow S T) (G := []) h2
            (ok_push (typing_regular h2).1 hfE)
        have K := typing_subst (F := []) (hL x f hxf1) h2'
        exact typing_subst (F := []) K h1'
    | app_1 hs1 _ => exact typing.app (ih1 _ hs1) h2
    | app_2 _ hs2 => exact typing.app h1 (ih2 _ hs2)
  | unit _ => cases hs
  | pair h1 h2 ih1 ih2 =>
    cases hs with
    | pair_1 hs1 _ => exact typing.pair (ih1 _ hs1) h2
    | pair_2 _ hs2 => exact typing.pair h1 (ih2 _ hs2)
  | inj1 _ ih =>
    cases hs with
    | inj1_1 hs1 => exact typing.inj1 (ih _ hs1)
  | inj2 _ ih =>
    cases hs with
    | inj2_1 hs1 => exact typing.inj2 (ih _ hs1)

/-- Progress: a closed well-typed term is a value or reduces. -/
theorem progress_result : progress := by
  intro t T h
  generalize hE : ([] : env typ) = E at h
  induction h with
  | var _ hb =>
    subst hE
    exact absurd hb binds_empty_inv
  | abs L hL _ =>
    exact Or.inl (value.abs (term_abs_to_body (typing_regular (typing.abs L hL)).2))
  | fix L hL _ =>
    exact Or.inl (value.fix (term_fix_to_body (typing_regular (typing.fix L hL)).2))
  | @«match» T Us L R E t1 p e t2 h1 hp he h2 ih1 _ _ =>
    subst hE
    have hb := term_match_to_body (typing_regular (typing.match L h1 hp he h2)).2
    have hl2 := (typing_regular h2).2
    right
    rcases ih1 rfl with hv1 | ⟨t1', hs1⟩
    · cases hm : pat_match p t1 with
      | some ts => exact ⟨_, red.match_some hv1 hb hl2 hm⟩
      | none => exact ⟨_, red.match_none hv1 hb hl2 hm⟩
    · exact ⟨_, red.match_t1 hs1 hb hl2⟩
  | app h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 rfl with hv1 | ⟨t1', hs1⟩
    · rcases ih2 rfl with hv2 | ⟨t2', hs2⟩
      · cases hv1 with
        | abs hb => exact Or.inr ⟨_, red.beta (body_to_term_abs hb) hv2⟩
        | fix hb => exact Or.inr ⟨_, red.fix (body_to_term_fix hb) hv2⟩
        | unit => cases h1
        | pair _ _ => cases h1
        | inj1 _ => cases h1
        | inj2 _ => cases h1
      · exact Or.inr ⟨_, red.app_2 hv1 hs2⟩
    · exact Or.inr ⟨_, red.app_1 hs1 (typing_regular h2).2⟩
  | unit _ => exact Or.inl value.unit
  | pair h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 rfl with hv1 | ⟨t1', hs1⟩
    · rcases ih2 rfl with hv2 | ⟨t2', hs2⟩
      · exact Or.inl (value.pair hv1 hv2)
      · exact Or.inr ⟨_, red.pair_2 hv1 hs2⟩
    · exact Or.inr ⟨_, red.pair_1 hs1 (typing_regular h2).2⟩
  | inj1 _ ih =>
    subst hE
    rcases ih rfl with hv | ⟨t', hs⟩
    · exact Or.inl (value.inj1 hv)
    · exact Or.inr ⟨_, red.inj1_1 hs⟩
  | inj2 _ ih =>
    subst hE
    rcases ih rfl with hv | ⟨t', hs⟩
    · exact Or.inl (value.inj2 hv)
    · exact Or.inr ⟨_, red.inj2_1 hs⟩

end LN.STLC_Data
