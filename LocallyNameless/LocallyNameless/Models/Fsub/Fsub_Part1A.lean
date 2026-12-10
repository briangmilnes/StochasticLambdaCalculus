/-
POPLmark challenge part 1A: transitivity of subtyping in System F with subtyping, paper §6.5.
The counterpart in Charguéraud's Rocq development is `ln/Fsub_Part1A.v` (Aydemir and
Charguéraud, March 2007).

`Fsub_Part1A.v` requires only TLC's `LibLN`, not the other Fsub files: it declares its own
pre-types, local closure, environments, well-formedness, and subtyping, with no terms and with
a `bind` type that has only the subtyping binding `bind_sub`. This file is therefore
self-contained (it imports only `LibEnv.lean` and `LibLN.lean`), and its definitions are in
`namespace LN.Fsub.Part1A`, so they do not clash with those of `Fsub_Definitions.lean`.

Definitions:

| #  | Rocq                                | Lean                                     |
| -- | ----------------------------------- | ---------------------------------------- |
| 1  | `typ` (`typ_top` … `typ_all`)       | `typ` (`.top`, `.bvar`, `.fvar`, `.arrow`, `.all`) |
| 2  | `open_tt_rec`, `open_tt`            | `open_tt_rec`, `open_tt`                 |
| 3  | `T open_tt_var X`                   | `open_tt T (typ.fvar X)`                 |
| 4  | `type`                              | `type`                                   |
| 5  | `bind` (`bind_sub` only)            | `bind` (`.sub` only)                     |
| 6  | `X ~<: T`                           | `X ~<: T` (scoped notation)              |
| 7  | `env := LibEnv.env bind`            | `env bind` of `LibEnv.lean`              |
| 8  | `wft`                               | `wft`                                    |
| 9  | `okt` (`okt_empty`, `okt_sub`)      | `okt` (`.empty`, `.sub`)                 |
| 10 | `sub`                               | `sub`                                    |
| 11 | `fv_tt`, `subst_tt`, `subst_tb`     | `fv_tt`, `subst_tt`, `subst_tb` (defined in the Rocq file; no proof in it uses them; `fv_tt` enters only through `gather_vars`) |
| 12 | `transitivity_on`                   | `transitivity_on`                        |
| 13 | `gather_vars`, `pick_fresh`, `apply_fresh` | `LibLN.lean`'s `gatherVars`, `pick_fresh`, `apply_fresh`, with `instance : HasFv typ := ⟨fv_tt⟩` |
| 14 | `get_env`, `apply_empty`, `unsimpl_map_bind`, `Hint`s | not needed: the Lean proofs instantiate `G := []` by hand |

Lemmas (13):

| #  | Rocq                     | Lean                     | Note |
| -- | ------------------------ | ------------------------ | ---- |
| 1  | `type_from_wft`          | `type_from_wft`          | `wft_type` in `Fsub_Infrastructure` |
| 2  | `wft_weaken`             | `wft_weaken`             | |
| 3  | `wft_narrow`             | `wft_narrow`             | |
| 4  | `ok_from_okt`            | `ok_from_okt`            | |
| 5  | `wft_from_env_has_sub`   | `wft_from_env_has_sub`   | |
| 6  | `wft_from_okt_sub`       | `wft_from_okt_sub`       | |
| 7  | `okt_narrow`             | `okt_narrow`             | |
| 8  | `sub_regular`            | `sub_regular`            | |
| 9  | `sub_reflexivity`        | `sub_reflexivity`        | |
| 10 | `sub_weakening`          | `sub_weakening`          | |
| 11 | `sub_narrowing_aux`      | `sub_narrowing_aux`      | |
| 12 | `sub_transitivity`       | `sub_transitivity`       | POPLmark 1A |
| 13 | `sub_narrowing`          | `sub_narrowing`          | POPLmark 1A |

All 13 are proved under the Rocq names; none is "not needed". The proofs are those of the
same-named lemmas of `Fsub_Infrastructure.lean` and `Fsub_Soundness.lean` without the
`bind_typ` cases. The Rocq proof applies `wft_weaken` with `G := []` inline (`apply_empty`); the Lean
file names that instance `wft_weaken_right` (row 38 of `Fsub_Infrastructure`), 1 extra
theorem.
-/
import LocallyNameless.LibEnv
import LocallyNameless.LibLN

namespace LN.Fsub.Part1A

/-! ## Description of the language -/

/-- Pre-types. -/
inductive typ : Type
  | top : typ
  | bvar : ℕ → typ
  | fvar : Atom → typ
  | arrow : typ → typ → typ
  | all : typ → typ → typ
  deriving DecidableEq, Repr

/-- Opening up a type binder occurring in a type. -/
@[simp] def open_tt_rec (K : ℕ) (U : typ) : typ → typ
  | .top         => .top
  | .bvar J      => if K = J then U else .bvar J
  | .fvar X      => .fvar X
  | .arrow T1 T2 => .arrow (open_tt_rec K U T1) (open_tt_rec K U T2)
  | .all T1 T2   => .all (open_tt_rec K U T1) (open_tt_rec (K + 1) U T2)

/-- `open_tt T U ≡ {0 ~> U} T`. -/
def open_tt (T U : typ) : typ := open_tt_rec 0 U T

/-- Locally closed pre-types. -/
inductive type : typ → Prop
  | top : type .top
  | var (X : Atom) : type (.fvar X)
  | arrow {T1 T2 : typ} : type T1 → type T2 → type (.arrow T1 T2)
  | all {T1 T2 : typ} (L : Finset Atom) :
      type T1 → (∀ X ∉ L, type (open_tt T2 (.fvar X))) → type (.all T1 T2)

/-- Bindings: only subtyping assumptions `X <: T`. -/
inductive bind : Type
  | sub : typ → bind

/-- `X ~<: T`: the environment binding the type variable `X` with upper bound `T`. -/
scoped notation:70 X:71 " ~<: " T:71 => single X (bind.sub T)

/-- `wft E T`: every type variable of `T` is bound in `E`. -/
inductive wft : env bind → typ → Prop
  | top {E : env bind} : wft E .top
  | var {U : typ} {E : env bind} {X : Atom} : binds X (bind.sub U) E → wft E (.fvar X)
  | arrow {E : env bind} {T1 T2 : typ} : wft E T1 → wft E T2 → wft E (.arrow T1 T2)
  | all {E : env bind} {T1 T2 : typ} (L : Finset Atom) :
      wft E T1 → (∀ X ∉ L, wft (E & X ~<: T1) (open_tt T2 (.fvar X))) →
      wft E (.all T1 T2)

/-- `okt E`: no duplicate bindings, and every bound is well formed where it is pushed. -/
inductive okt : env bind → Prop
  | empty : okt []
  | sub {E : env bind} {X : Atom} {T : typ} :
      okt E → wft E T → X ∉ dom E → okt (E & X ~<: T)

/-- The subtyping relation `E ⊢ S <: T`. -/
inductive sub : env bind → typ → typ → Prop
  | top {E : env bind} {S : typ} : okt E → wft E S → sub E S .top
  | refl_tvar {E : env bind} {X : Atom} :
      okt E → wft E (.fvar X) → sub E (.fvar X) (.fvar X)
  | trans_tvar {U : typ} {E : env bind} {T : typ} {X : Atom} :
      binds X (bind.sub U) E → sub E U T → sub E (.fvar X) T
  | arrow {E : env bind} {S1 S2 T1 T2 : typ} :
      sub E T1 S1 → sub E S2 T2 → sub E (.arrow S1 S2) (.arrow T1 T2)
  | all {E : env bind} {S1 S2 T1 T2 : typ} (L : Finset Atom) :
      sub E T1 S1 →
      (∀ X ∉ L, sub (E & X ~<: T1) (open_tt S2 (.fvar X)) (open_tt T2 (.fvar X))) →
      sub E (.all S1 S2) (.all T1 T2)

/-! ## Additional definitions -/

/-- Free type variables of a type. -/
@[simp] def fv_tt : typ → Finset Atom
  | .top         => ∅
  | .bvar _      => ∅
  | .fvar X      => {X}
  | .arrow T1 T2 => fv_tt T1 ∪ fv_tt T2
  | .all T1 T2   => fv_tt T1 ∪ fv_tt T2

/-- Makes types visible to `pick_fresh` and `apply_fresh` (TLC `gather_vars`, which gathers
`fv_tt` of types). -/
instance : HasFv typ := ⟨fv_tt⟩

/-- Substitution for free type variables in types. -/
@[simp] def subst_tt (Z : Atom) (U : typ) : typ → typ
  | .top         => .top
  | .bvar J      => .bvar J
  | .fvar X      => if X = Z then U else .fvar X
  | .arrow T1 T2 => .arrow (subst_tt Z U T1) (subst_tt Z U T2)
  | .all T1 T2   => .all (subst_tt Z U T1) (subst_tt Z U T2)

/-- Substitution for free type variables in a binding. -/
@[simp] def subst_tb (Z : Atom) (P : typ) : bind → bind
  | .sub T => .sub (subst_tt Z P T)

/-! ## Properties of well-formedness of a type in an environment -/

/-- A type well formed in an environment is locally closed. -/
theorem type_from_wft {E : env bind} {T : typ} (h : wft E T) : type T := by
  induction h with
  | top => exact type.top
  | var _ => exact type.var _
  | arrow _ _ ih1 ih2 => exact type.arrow ih1 ih2
  | all L _ _ ih1 ih2 => exact type.all L ih1 ih2

/-- Well-formedness through weakening. -/
theorem wft_weaken {G : env bind} {T : typ} {E F : env bind} (h : wft (E & G) T)
    (hok : ok (E & F & G)) : wft (E & F & G) T := by
  generalize hK : E & G = K at h
  induction h generalizing G with
  | top => exact wft.top
  | var hb => subst hK; exact wft.var (binds_weaken hb hok)
  | arrow _ _ ih1 ih2 => subst hK; exact wft.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K T1 T2 L _ _ ih1 ih2 =>
    subst hK
    apply_fresh (wft.all · (ih1 hok rfl)) as X
    have hX : X ∉ dom (E & F & G) := by notin_solve
    exact ih2 X (by notin_solve) (G := G & X ~<: T1) (ok_push hok hX) rfl

/-- Weakening on the right, the `G := []` instance of `wft_weaken`. -/
theorem wft_weaken_right {T : typ} {E F : env bind} (h : wft E T) (hok : ok (E & F)) :
    wft (E & F) T :=
  wft_weaken (G := []) h hok

/-- Well-formedness through narrowing. -/
theorem wft_narrow {V : typ} {F : env bind} {U T : typ} {E : env bind} {X : Atom}
    (h : wft (E & X ~<: V & F) T) (hok : ok (E & X ~<: U & F)) : wft (E & X ~<: U & F) T := by
  generalize hK : E & X ~<: V & F = K at h
  induction h generalizing F with
  | top => exact wft.top
  | @var U' K Y hb =>
    subst hK
    by_cases hY : Y = X
    · subst hY; exact wft.var (binds_mid hok)
    · refine wft.var (U := U') ?_
      unfold binds at hb ⊢
      rw [get_remove hY] at hb ⊢
      exact hb
  | arrow _ _ ih1 ih2 => subst hK; exact wft.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K T1 T2 L _ _ ih1 ih2 =>
    subst hK
    apply_fresh (wft.all · (ih1 hok rfl)) as Y
    have hY : Y ∉ dom (E & X ~<: U & F) := by notin_solve
    exact ih2 Y (by notin_solve) (F := F & Y ~<: T1) (ok_push hok hY) rfl

/-! ## Well-formed environments and types well formed in them -/

/-- A well-formed environment has no duplicate keys. -/
theorem ok_from_okt {E : env bind} (h : okt E) : ok E := by
  induction h with
  | empty => exact ok.nil
  | sub _ _ hX ih => exact ok_push ih hX

/-- The bound of a subtyping assumption in a well-formed environment is well formed. -/
theorem wft_from_env_has_sub {x : Atom} {U : typ} {E : env bind} (hE : okt E)
    (hb : binds x (bind.sub U) E) : wft E U := by
  induction hE with
  | empty => exact absurd hb binds_empty_inv
  | sub hE hw hX ih =>
    have hok := ok_from_okt (okt.sub hE hw hX)
    rcases binds_push_inv hb with ⟨_, h⟩ | ⟨_, hb'⟩
    · cases h; exact wft_weaken_right hw hok
    · exact wft_weaken_right (ih hb') hok

theorem wft_from_okt_sub {x : Atom} {T : typ} {E : env bind} (h : okt (E & x ~<: T)) :
    wft E T := by
  cases h with
  | sub _ hw _ => exact hw

/-! ## Properties of well-formedness of an environment -/

/-- Environment well-formedness through narrowing. -/
theorem okt_narrow {V : typ} {E F : env bind} {U : typ} {X : Atom}
    (h : okt (E & X ~<: V & F)) (hU : wft E U) : okt (E & X ~<: U & F) := by
  induction F with
  | nil =>
    cases h with
    | sub h1 _ h3 => exact okt.sub h1 hU h3
  | cons p F ih =>
    obtain ⟨Y, B⟩ := p
    cases B with
    | sub T =>
      have hd : Y ∉ dom (E & X ~<: V & F) → Y ∉ dom (E & X ~<: U & F) := by simp
      have h' : okt (E & X ~<: V & F & Y ~<: T) := h
      cases h' with
      | sub h1 h2 h3 =>
        have ih' := ih h1
        exact okt.sub (E := E & X ~<: U & F) ih' (wft_narrow h2 (ok_from_okt ih')) (hd h3)

/-! ## Regularity of subtyping -/

/-- Subtyping holds only between types well formed in a well-formed environment. -/
theorem sub_regular {E : env bind} {S T : typ} (h : sub E S T) :
    okt E ∧ wft E S ∧ wft E T := by
  induction h with
  | top hok hw => exact ⟨hok, hw, wft.top⟩
  | refl_tvar hok hw => exact ⟨hok, hw, hw⟩
  | trans_tvar hb _ ih => exact ⟨ih.1, wft.var hb, ih.2.2⟩
  | arrow _ _ ih1 ih2 => exact ⟨ih1.1, wft.arrow ih1.2.2 ih2.2.1, wft.arrow ih1.2.1 ih2.2.2⟩
  | @all E S1 S2 T1 T2 L _ _ ih1 ih2 =>
    refine ⟨ih1.1, ?_, wft.all L ih1.2.1 fun X hX => (ih2 X hX).2.2⟩
    apply_fresh (wft.all · ih1.2.2) as X
    exact wft_narrow (V := T1) (F := []) (ih2 X (by notin_solve)).2.1
      (ok_push (ok_from_okt ih1.1) (by notin_solve))

/-! ## Properties of subtyping -/

/-- Reflexivity (1). -/
theorem sub_reflexivity {E : env bind} {T : typ} (hok : okt E) (hw : wft E T) : sub E T T := by
  induction hw with
  | top => exact sub.top hok wft.top
  | var hb => exact sub.refl_tvar hok (wft.var hb)
  | arrow _ _ ih1 ih2 => exact sub.arrow (ih1 hok) (ih2 hok)
  | @all E T1 T2 L h1 _ ih1 ih2 =>
    apply_fresh (sub.all · (ih1 hok)) as X
    exact ih2 X (by notin_solve) (okt.sub hok h1 (by notin_solve))

/-- Weakening (2). -/
theorem sub_weakening {E F G : env bind} {S T : typ} (h : sub (E & G) S T)
    (hok : okt (E & F & G)) : sub (E & F & G) S T := by
  generalize hK : E & G = K at h
  induction h generalizing G with
  | top _ hw => subst hK; exact sub.top hok (wft_weaken hw (ok_from_okt hok))
  | refl_tvar _ hw => subst hK; exact sub.refl_tvar hok (wft_weaken hw (ok_from_okt hok))
  | trans_tvar hb _ ih =>
    subst hK; exact sub.trans_tvar (binds_weaken hb (ok_from_okt hok)) (ih hok rfl)
  | arrow _ _ ih1 ih2 => subst hK; exact sub.arrow (ih1 hok rfl) (ih2 hok rfl)
  | @all K S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hK
    have h1 := ih1 hok rfl
    apply_fresh (sub.all · h1) as X
    have hX : X ∉ dom (E & F & G) := by notin_solve
    exact ih2 X (by notin_solve) (G := G & X ~<: T1) (okt.sub hok (sub_regular h1).2.1 hX) rfl

/-! ## Narrowing and transitivity (3) -/

/-- Subtyping is transitive through `Q`. -/
def transitivity_on (Q : typ) : Prop :=
  ∀ (E : env bind) (S T : typ), sub E S Q → sub E Q T → sub E S T

/-- Narrowing, assuming transitivity at the bound `Q` being narrowed. -/
theorem sub_narrowing_aux {Q : typ} {F E : env bind} {Z : Atom} {P S T : typ}
    (hQ : transitivity_on Q) (h : sub (E & Z ~<: Q & F) S T) (hPQ : sub E P Q) :
    sub (E & Z ~<: P & F) S T := by
  have hPw := (sub_regular hPQ).2.1
  generalize hG : E & Z ~<: Q & F = G at h
  induction h generalizing F with
  | top hok hw =>
    subst hG
    have hok' := okt_narrow hok hPw
    exact sub.top hok' (wft_narrow hw (ok_from_okt hok'))
  | refl_tvar hok hw =>
    subst hG
    have hok' := okt_narrow hok hPw
    exact sub.refl_tvar hok' (wft_narrow hw (ok_from_okt hok'))
  | @trans_tvar U G T X hb hUT ih =>
    subst hG
    have hok := (sub_regular hUT).1
    have hok' := okt_narrow hok hPw
    by_cases hX : X = Z
    · subst hX
      cases binds_functional hb (binds_mid (ok_from_okt hok))
      refine sub.trans_tvar (U := P) (binds_mid (ok_from_okt hok')) ?_
      have h1 := sub_weakening (E := E) (F := X ~<: P & F) (G := []) hPQ
        (by simpa only [concat_nil, concat_assoc] using hok')
      simp only [concat_nil, concat_assoc] at h1
      exact hQ _ _ _ h1 (ih rfl)
    · refine sub.trans_tvar (U := U) ?_ (ih rfl)
      unfold binds at hb ⊢
      rw [get_remove hX] at hb ⊢
      exact hb
  | arrow _ _ ih1 ih2 => subst hG; exact sub.arrow (ih1 rfl) (ih2 rfl)
  | @all G S1 S2 T1 T2 L _ _ ih1 ih2 =>
    subst hG
    exact sub.all L (ih1 rfl) fun X hX => ih2 X hX (F := F & X ~<: T1) rfl

/-- Transitivity (3): POPLmark 1A. -/
theorem sub_transitivity (Q : typ) : transitivity_on Q := by
  intro E S T hSQ hQT
  have W : type Q := type_from_wft (sub_regular hSQ).2.2
  induction W generalizing E S T with
  | top =>
    cases hQT with
    | top hok _ => exact sub.top hok (sub_regular hSQ).2.1
  | var X =>
    generalize hQ : typ.fvar X = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ; exact hQT
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow _ _ _ _ => cases hQ
    | all _ _ _ _ _ => cases hQ
  | @arrow Q1 Q2 _ _ ih1 ih2 =>
    generalize hQ : typ.arrow Q1 Q2 = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow hTS1 hS2T2 _ _ =>
      cases hQ
      cases hQT with
      | top hok _ => exact sub.top hok (sub_regular (sub.arrow hTS1 hS2T2)).2.1
      | arrow hU1 hU2 => exact sub.arrow (ih1 _ _ _ hU1 hTS1) (ih2 _ _ _ hS2T2 hU2)
    | all _ _ _ _ _ => cases hQ
  | @all Q1 Q2 L _ _ ih1 ih2 =>
    generalize hQ : typ.all Q1 Q2 = Q' at hSQ
    induction hSQ with
    | top _ _ => cases hQ
    | refl_tvar _ _ => cases hQ
    | trans_tvar hb _ ih => exact sub.trans_tvar hb (ih hQT hQ)
    | arrow _ _ _ _ => cases hQ
    | @all E S1 S2 T1 T2 L1 hTS1 hS2 _ _ =>
      cases hQ
      cases hQT with
      | top hok _ => exact sub.top hok (sub_regular (sub.all L1 hTS1 hS2)).2.1
      | all L2 hU1 hU2 =>
        apply_fresh (sub.all · (ih1 _ _ _ hU1 hTS1)) as Y
        have hn := sub_narrowing_aux (F := []) (ih1 · · ·) (hS2 Y (by notin_solve)) hU1
        exact ih2 Y (by notin_solve) _ _ _ hn (hU2 Y (by notin_solve))

/-- Narrowing (3): POPLmark 1A. -/
theorem sub_narrowing {Q : typ} {E F : env bind} {Z : Atom} {P S T : typ}
    (hPQ : sub E P Q) (h : sub (E & Z ~<: Q & F) S T) : sub (E & Z ~<: P & F) S T :=
  sub_narrowing_aux (sub_transitivity Q) h hPQ

end LN.Fsub.Part1A
