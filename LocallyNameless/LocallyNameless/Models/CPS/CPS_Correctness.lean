/-
Correctness of the CPS transformation: `cps_correctness`, the semantic preservation of the
call-by-value CPS transformation with respect to big-step evaluation. The counterpart in
Charguéraud's Rocq development is `ln/CPS_Correctness.v` (January 2009).

Lemmas (13):

| #  | Rocq                   | Lean                   | Note |
| -- | ---------------------- | ---------------------- | ---- |
| 1  | `eval_to_value`        | `eval_to_value`        | |
| 2  | `eval_value`           | `eval_value`           | |
| 3  | `eval_red_values`      | `eval_red_values`      | |
| 4  | `eval_red_values_bis`  | `eval_red_values_bis`  | |
| 5  | `cps_of_value`         | `cps_of_value`         | |
| 6  | `cpsval_value`         | `cpsval_value`         | |
| 7  | `cps_fv`               | `cps_fv`               | |
| 8  | `cps_rename`           | `cps_rename`           | |
| 9  | `cps_rename_body`      | `cps_rename_body`      | |
| 10 | `cps_subst`            | `cps_subst`            | |
| 11 | `cps_open`             | `cps_open`             | |
| 12 | `cps_correct_ind`      | `cps_correct_ind`      | the last step applies the induction hypothesis for `t3 ^^ v2` directly; the Rocq proof inverts it and rebuilds the same derivation |
| 13 | `cps_correctness`      | `cps_correctness`      | proves `cps_correctness_statement` |

Tactics: the Rocq tactics `protect_left` and `simpl_cps` (a workaround for `rewrite cps_fix at 2`)
are not needed. Lean generates one unfolding equation per clause of the well-founded
definition of `cps`, and `simp only [cps]` rewrites `cps` only at an argument headed by a
constructor, so each side of an equation unfolds independently.

Lean helpers with no Rocq counterpart (they replace `calc_open` and the local-closure
`Hint Extern`s): `open_app_bvar0`, `open_cps_app_body`, `open_cps_cont`, `open_cps_cont_2`,
`lc_cps_cont`, `lc_cps_cont_2`. Each states the opening, or the local closure, of one of the
fixed continuation shapes the transformation builds, with its subterms as variables so that
`simp` does not unfold them.
-/
import LocallyNameless.Models.CPS.CPS_Infrastructure

namespace LN.CPS

open trm

/-! ## Properties of the big-step evaluation relation -/

/-- If `t` evaluates to `v`, then `v` is a value. -/
theorem eval_to_value {t v : trm} (h : eval t v) : value v := by
  induction h with
  | val hv => exact hv
  | red _ _ _ _ _ ih3 => exact ih3

/-- A value evaluates only to itself. -/
theorem eval_value {v v' : trm} (E : eval v v') (V : value v) : v' = v := by
  cases V <;> cases E <;> rfl

/-- The reduction rule for an abstraction applied to a value. -/
theorem eval_red_values {t1 v2 r : trm} (hb : body t1) (hv : value v2)
    (h : eval (t1 ^ v2) r) : eval (app (abs t1) v2) r :=
  eval.red (eval.val (value.abs (body_to_term_abs hb))) (eval.val hv) h

/-- The reduction rule for an abstraction applied to two values. -/
theorem eval_red_values_bis {t1 v2 v3 r : trm} (hb : body t1) (hv2 : value v2)
    (hv3 : value v3) (h : eval (app (t1 ^ v2) v3) r) : eval (app (app (abs t1) v2) v3) r := by
  cases h with
  | val hv => cases hv
  | red F1 F2 F3 =>
    rw [eval_value F2 hv3] at F3
    exact eval.red (eval_red_values hb hv2 F1) (eval.val hv3) F3

/-! ## Openings and local closure of the continuations (Lean helpers) -/

theorem open_app_bvar0 {T : trm} (u : trm) (hT : lc T) : app (bvar 0) T ^ u = app u T := by
  simp [open_trm, open_rec_term _ hT]

theorem open_cps_app_body {C1 C2 : trm} (k : trm) (h1 : lc C1) (h2 : lc C2) :
    app C1 (abs (app C2 (abs (app (app (bvar 1) (bvar 0)) (bvar 2))))) ^ k
      = app C1 (abs (app C2 (abs (app (app (bvar 1) (bvar 0)) k)))) := by
  simp [open_trm, open_rec_term _ h1, open_rec_term _ h2]

theorem open_cps_cont {C2 k : trm} (T : trm) (h2 : lc C2) (hk : lc k) :
    app C2 (abs (app (app (bvar 1) (bvar 0)) k)) ^ T
      = app C2 (abs (app (app T (bvar 0)) k)) := by
  simp [open_trm, open_rec_term _ h2, open_rec_term _ hk]

theorem open_cps_cont_2 {T k : trm} (u : trm) (hT : lc T) (hk : lc k) :
    app (app T (bvar 0)) k ^ u = app (app T u) k := by
  simp [open_trm, open_rec_term _ hT, open_rec_term _ hk]

theorem lc_cps_cont_2 {T k : trm} (hT : lc T) (hk : lc k) :
    lc (abs (app (app T (bvar 0)) k)) :=
  lc.abs ∅ fun w _ => by
    rw [open_cps_cont_2 _ hT hk]
    exact lc.app (lc.app hT (lc.var w)) hk

theorem lc_cps_cont {C2 k : trm} (h2 : lc C2) (hk : lc k) :
    lc (abs (app C2 (abs (app (app (bvar 1) (bvar 0)) k)))) :=
  lc.abs ∅ fun z _ => by
    rw [open_cps_cont _ h2 hk]
    exact lc.app h2 (lc_cps_cont_2 (lc.var z) hk)

/-! ## Properties of the CPS transformation -/

/-- `cps` and `cpsval` on values. -/
theorem cps_of_value {v : trm} (V : value v) : cps v = abs (app (bvar 0) (cpsval v)) := by
  cases V <;> rw [cps_fix] <;> rfl

/-- `cpsval` of a value is a value. -/
theorem cpsval_value {v : trm} (V : value v) : value (cpsval v) := by
  cases V with
  | cst n => exact value.cst n
  | abs h => exact value.abs (cps_term_abs h)

/-- `cps` introduces no free variable. -/
theorem cps_fv {t : trm} (x : Atom) (T : lc t) (hx : x ∉ fv t) : x ∉ fv (cps t) := by
  revert hx
  refine term_size (fun t => x ∉ fv t → x ∉ fv (cps t)) ?_ ?_ ?_ ?_ t T
  · intro y hy; simpa [cps] using hy
  · intro n _; simp [cps]
  · intro t1 t2 _ ih1 _ ih2 hx
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [cps, ih1 hx.1, ih2 hx.2]
  · intro t1 hb ih hx
    have hx' : x ∉ fv t1 := hx
    simp only [cps, fv, Finset.empty_union]
    by_cases hxy : x = fresh (fv t1)
    · rw [hxy]; exact close_var_notin _ _
    · exact close_var_notin_keep _
        (ih t1 _ (fresh_not_mem _) rfl (open_var_term hb _) (open_fresh hx' hxy))

/-- `cps` commutes with renaming to a fresh name. -/
theorem cps_rename {t : trm} (T : lc t) : ∀ x y, y ∉ fv t →
    cps (subst x (fvar y) t) = subst x (fvar y) (cps t) := by
  refine term_size
    (fun t => ∀ x y, y ∉ fv t → cps (subst x (fvar y) t) = subst x (fvar y) (cps t))
    ?_ ?_ ?_ ?_ t T
  · intro z x y _
    by_cases hz : z = x <;> simp [hz, cps]
  · intro n x y _; simp [cps]
  · intro t1 t2 _ ih1 _ ih2 x y hy
    simp only [fv, Finset.mem_union, not_or] at hy
    simp only [subst, cps]
    rw [ih1 x y hy.1, ih2 x y hy.2]
  · intro t1 hb ih x y hy
    have hy' : y ∉ fv t1 := hy
    -- The renaming argument of the Rocq proof, for every term of the size of `t1`.
    have key : ∀ s w a, w ∉ fv s → a ∉ fv s → trm_size s = trm_size t1 → body s →
        close_var w (cps (s ^ fvar w)) = close_var a (cps (s ^ fvar a)) := by
      intro s w a hw ha hs hbs
      by_cases hwa : w = a
      · rw [hwa]
      · have hwo : w ∉ fv (s ^ fvar a) := open_fresh hw hwa
        rw [subst_intro (fvar w) ha, ih s a ha hs (open_var_term hbs a) a w hwo,
          close_var_rename a (cps_fv w (open_var_term hbs a) hwo)]
    obtain ⟨a, ha⟩ := exists_fresh (fv (subst x (fvar y) t1) ∪ fv t1 ∪ {x, y})
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨⟨ha1, ha2⟩, hax, hay⟩ := ha
    simp only [subst, cps]
    rw [key (subst x (fvar y) t1) _ a (fresh_not_mem _) ha1 (trm_size_rename x y t1)
        (body_subst hb (lc.var y)),
      key t1 _ a (fresh_not_mem _) ha2 rfl hb, subst_open_var t1 hax (lc.var y),
      ih t1 a ha2 rfl (open_var_term hb a) x y (open_fresh hy' fun e => hay e.symm),
      close_var_subst _ (by simpa using hay) hax]

/-- `cps` does not depend on the name used to open a body. -/
theorem cps_rename_body {y x : Atom} {t : trm} (hy : y ∉ fv t) (hx : x ∉ fv t) (hb : body t) :
    close_var x (cps (t ^ fvar x)) = close_var y (cps (t ^ fvar y)) := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hxo : x ∉ fv (t ^ fvar y) := open_fresh hx hxy
    rw [subst_intro (fvar x) hy, cps_rename (open_var_term hb y) y x hxo,
      close_var_rename y (cps_fv x (open_var_term hb y) hxo)]

/-- `cps` commutes with substitution of a value. -/
theorem cps_subst (z : Atom) {v t : trm} (T : lc t) (V : value v) :
    cps (subst z v t) = subst z (cpsval v) (cps t) := by
  have hlv := value_regular V
  induction T with
  | var x =>
    by_cases hx : x = z
    · simp only [subst, hx, ↓reduceIte]
      rw [cps_of_value V]
      simp [cps]
    · simp [hx, cps]
  | cst n => simp [cps]
  | app _ _ ih1 ih2 =>
    simp only [subst, cps]
    rw [ih1, ih2]
  | @abs t1 L h ih =>
    obtain ⟨a, ha⟩ := exists_fresh (L ∪ fv (subst z v t1) ∪ fv (cpsval v) ∪ fv t1 ∪ {z})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
    obtain ⟨⟨⟨⟨haL, ha1⟩, ha2⟩, ha3⟩, haz⟩ := ha
    have hb : body t1 := ⟨L, h⟩
    simp only [subst, cps]
    rw [cps_rename_body ha1 (fresh_not_mem _) (body_subst hb hlv),
      cps_rename_body ha3 (fresh_not_mem _) hb, subst_open_var t1 haz hlv, ih a haL,
      close_var_subst _ ha2 haz]

/-- `cps` commutes with opening by a value. -/
theorem cps_open {t1 v : trm} (V : value v) (B : body t1) :
    cps (t1 ^ v) = cps_abs_body t1 ^ cpsval v := by
  have hy := fresh_not_mem (fv t1)
  have hc := cps_term (open_var_term B (fresh (fv t1)))
  simp only [cps_abs_body]
  rw [subst_intro v hy, cps_subst _ (open_var_term B _) V,
    subst_intro (cpsval v) (close_var_notin (fresh (fv t1)) (cps (t1 ^ fvar (fresh (fv t1))))),
    ← close_var_open _ hc]

/-! ## Semantic preservation of the CPS transformation -/

theorem cps_correct_ind {v t k r : trm} (E : eval t v) :
    eval (app k (cpsval v)) r → value k → eval (app (cps t) k) r := by
  induction E generalizing k r with
  | val hv =>
    intro EV VK
    rw [cps_of_value hv]
    have hc := cpsval_term hv
    refine eval_red_values (term_abs_to_body (lc_abs_app_bvar0 hc)) VK ?_
    rw [open_app_bvar0 _ hc]
    exact EV
  | @red v2 t3 v3 t1 t2 E1 E2 E3 ih1 ih2 ih3 =>
    intro EV VK
    have hk := value_regular VK
    have h3 : lc (abs t3) := (eval_regular E1).2
    have hv2 := eval_to_value E2
    have hc1 := cps_term (eval_regular E1).1
    have hc2 := cps_term (eval_regular E2).1
    have ht3 := cps_term_abs h3
    have hO := cps_term (eval_regular (eval.red E1 E2 E3)).1
    simp only [cps] at hO ⊢
    refine eval_red_values (term_abs_to_body hO) VK ?_
    rw [open_cps_app_body _ hc1 hc2]
    refine ih1 ?_ (value.abs (lc_cps_cont hc2 hk))
    rw [show cpsval (abs t3) = abs (cps_abs_body t3) from rfl]
    refine eval_red_values (term_abs_to_body (lc_cps_cont hc2 hk)) (value.abs ht3) ?_
    rw [open_cps_cont _ hc2 hk]
    refine ih2 ?_ (value.abs (lc_cps_cont_2 ht3 hk))
    refine eval_red_values (term_abs_to_body (lc_cps_cont_2 ht3 hk)) (cpsval_value hv2) ?_
    rw [open_cps_cont_2 _ ht3 hk]
    refine eval_red_values_bis (term_abs_to_body ht3) (cpsval_value hv2) VK ?_
    rw [← cps_open hv2 (term_abs_to_body h3)]
    exact ih3 EV VK

/-- Correctness of the CPS transformation: if `t` evaluates to the value `v`, then the
CPS transform of `t`, applied to the identity continuation, evaluates to `cpsval v`. -/
theorem cps_correctness : cps_correctness_statement := by
  intro v t E V
  have hc := cpsval_term V
  have hid : lc trm_id := lc.abs ∅ fun x _ => by
    simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte]
    exact lc.var x
  refine cps_correct_ind E ?_ (value.abs hid)
  refine eval_red_values (term_abs_to_body hid) (cpsval_value V) ?_
  simp only [hpow_eq_open_trm, open_trm, open_rec, ↓reduceIte]
  exact eval.val (cpsval_value V)

end LN.CPS
