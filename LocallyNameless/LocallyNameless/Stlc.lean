/-
Charguéraud 2012, §5.3 and §6.1–§6.4: the simply-typed λ-calculus λ→ in locally nameless style
and its type soundness for call-by-value reduction.

| # | Paper (section)              | Paper statement                                        | Lean                   |
| - | ---------------------------- | ------------------------------------------------------ | ---------------------- |
| 1 | simple types (§5.3)          | T := A ∣ T1 → T2                                       | `typ`                  |
| 2 | typing (§5.3)                | E ⊢ t : T, rules typing-var, typing-abs, typing-app    | `typing`               |
| 3 | typing regular (§5.3)        | E ⊢ t : T ⇒ ok E ∧ lc t                                | `typing_regular`       |
| 4 | typing weaken' (§6.1)        | E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T          | `typing_weaken_mid`    |
| 5 | typing weaken (§6.1)         | E ⊢ t : T ∧ ok (E, F) ⇒ E, F ⊢ t : T                   | `typing_weaken`        |
| 6 | typing subst' (§6.2)         | E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z → u] t : T | `typing_subst_mid`     |
| 7 | typing subst (§6.2)          | E, z : U ⊢ t : T ∧ E ⊢ u : U ⇒ E ⊢ [z → u] t : T       | `typing_subst`         |
| 8 | preservation (§6.3)          | E ⊢ t : T ∧ t −→cbv t' ⇒ E ⊢ t' : T                    | `preservation`         |
| 9 | progress (§6.4)              | ∅ ⊢ t : T ⇒ value t ∨ ∃ t', t −→cbv t'                 | `progress`             |

Environments are the lists of `Env.lean`; the paper's `E, F, G` is `E & F & G`, defined as
the list `G ++ F ++ E` internally, and `E, x : T` is `E & x ~ T`.
Atomic types `A` are `typ.base n` for `n : ℕ`.

The proofs follow the paper's: weakening and substitution are generalized with a middle
environment and proved by induction on the typing derivation; the abstraction case picks
the cofinite set `L ∪ dom (E, F, G)` (§6.1) or `L ∪ {z}` (§6.2); preservation rewrites
`t3^v2` to `[x → v2](t3^x)` with `subst_intro` for a fresh `x` (§6.3).
-/
import LocallyNameless.Reduction
import LocallyNameless.Env

namespace LN

open trm

/-- Simple types: `T := A | T1 → T2`. -/
inductive typ : Type
  | base  : ℕ → typ
  | arrow : typ → typ → typ
  deriving DecidableEq, Repr

/-- `E ⊢ t : T`. -/
inductive typing : env typ → trm → typ → Prop
  | var {E : env typ} {x : Atom} {T : typ} : ok E → get x E = some T → typing E (fvar x) T
  | abs {E : env typ} {t : trm} {T1 T2 : typ} (L : Finset Atom) :
      (∀ x ∉ L, typing (E & x ~ T1) (t ^ fvar x) T2) → typing E (abs t) (typ.arrow T1 T2)
  | app {E : env typ} {t1 t2 : trm} {T1 T2 : typ} :
      typing E t1 (typ.arrow T1 T2) → typing E t2 T1 → typing E (app t1 t2) T2

/-- Typing regular (§5.3): `E ⊢ t : T ⇒ ok E ∧ lc t`. -/
theorem typing_regular {E : env typ} {t : trm} {T : typ} (h : typing E t T) : ok E ∧ lc t := by
  induction h with
  | var hok _ => exact ⟨hok, lc.var _⟩
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := exists_fresh L
    exact ⟨(ok_cons_inv (ih x hx).1).1, lc.abs L fun y hy => (ih y hy).2⟩
  | app _ _ ih1 ih2 => exact ⟨ih1.1, lc.app ih1.2 ih2.2⟩

/-- Typing weaken' (§6.1): `E, G ⊢ t : T ∧ ok (E, F, G) ⇒ E, F, G ⊢ t : T`. -/
theorem typing_weaken_mid {E F G : env typ} {t : trm} {T : typ} (h : typing (E & G) t T)
    (hok : ok (E & F & G)) : typing (E & F & G) t T := by
  generalize hE' : E & G = E' at h
  induction h generalizing G with
  | var _ hb =>
    subst hE'
    exact typing.var hok (get_weaken hb hok)
  | @abs E' t T1 T2 L _ ih =>
    subst hE'
    refine typing.abs (L ∪ dom (E & F & G)) fun x hx => ?_
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (G := G & x ~ T1) (ok.cons hok hx.2) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 hok rfl) (ih2 hok rfl)

/-- Typing weaken (§6.1): `E ⊢ t : T ∧ ok (E, F) ⇒ E, F ⊢ t : T`. -/
theorem typing_weaken {E F : env typ} {t : trm} {T : typ} (h : typing E t T)
    (hok : ok (E & F)) : typing (E & F) t T :=
  typing_weaken_mid (G := []) h hok

/-- Typing subst' (§6.2): `E, z : U, F ⊢ t : T ∧ E ⊢ u : U ⇒ E, F ⊢ [z → u] t : T`. -/
theorem typing_subst_mid {E F : env typ} {z : Atom} {U T : typ} {t u : trm}
    (h : typing (E & z ~ U & F) t T) (hu : typing E u U) :
    typing (E & F) (subst z u t) T := by
  generalize hE' : E & z ~ U & F = E' at h
  induction h generalizing F with
  | @var E' x T hok hb =>
    subst hE'
    by_cases hx : x = z
    · subst hx
      rw [get_mid hok] at hb
      cases hb
      simp only [subst_fvar, ↓reduceIte]
      exact typing_weaken hu (ok_remove hok)
    · simp only [subst_fvar, hx, ↓reduceIte]
      exact typing.var (ok_remove hok) (by rw [← get_remove hx]; exact hb)
  | @abs E' t T1 T2 L _ ih =>
    subst hE'
    simp only [subst_abs]
    refine typing.abs (L ∪ {z}) fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    rw [← subst_open_var t (Ne.symm hx.2) (typing_regular hu).2]
    exact ih x hx.1 (F := F & x ~ T1) rfl
  | app _ _ ih1 ih2 =>
    subst hE'
    exact typing.app (ih1 rfl) (ih2 rfl)

/-- Typing subst (§6.2): `E, z : U ⊢ t : T ∧ E ⊢ u : U ⇒ E ⊢ [z → u] t : T`. -/
theorem typing_subst {E : env typ} {z : Atom} {U T : typ} {t u : trm}
    (h : typing (E & z ~ U) t T) (hu : typing E u U) : typing E (subst z u t) T :=
  typing_subst_mid (F := []) h hu

/-- Preservation (§6.3): `E ⊢ t : T ∧ t −→cbv t' ⇒ E ⊢ t' : T`. -/
theorem preservation {E : env typ} {t t' : trm} {T : typ} (h : typing E t T) (hs : cbv t t') :
    typing E t' T := by
  induction h generalizing t' with
  | var _ _ => cases hs
  | abs _ _ _ => cases hs
  | @app E t1 t2 T1 T2 h1 h2 ih1 ih2 =>
    cases hs with
    | @reduce t3 _ _ _ =>
      cases h1 with
      | abs L hL =>
        obtain ⟨x, hx⟩ := exists_fresh (L ∪ fv t3)
        simp only [Finset.mem_union, not_or] at hx
        rw [subst_intro t2 hx.2]
        exact typing_subst (hL x hx.1) h2
    | app_1 hs1 _ => exact typing.app (ih1 hs1) h2
    | app_2 _ hs2 => exact typing.app h1 (ih2 hs2)

/-- Progress (§6.4): `∅ ⊢ t : T ⇒ value t ∨ ∃ t', t −→cbv t'`. -/
theorem progress {t : trm} {T : typ} (h : typing [] t T) : value t ∨ ∃ t', cbv t t' := by
  generalize hE : ([] : env typ) = E at h
  induction h with
  | var _ hb =>
    subst hE
    cases hb
  | abs L hL _ =>
    exact Or.inl (value.abs ((lc_abs_iff_body _).1 (typing_regular (typing.abs L hL)).2))
  | app h1 h2 ih1 ih2 =>
    subst hE
    rcases ih1 rfl with hv1 | ⟨t1', hs1⟩
    · rcases ih2 rfl with hv2 | ⟨t2', hs2⟩
      · cases hv1 with
        | abs hb => exact Or.inr ⟨_, cbv.reduce hb hv2⟩
      · exact Or.inr ⟨_, cbv.app_2 hv1 hs2⟩
    · exact Or.inr ⟨_, cbv.app_1 hs1 (typing_regular h2).2⟩

end LN
