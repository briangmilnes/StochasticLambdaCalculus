/-
Imperative λ-calculus: big-step semantics.

Lean port of `RocqDevelopments/formalmetacoq/omni/Big.v`.
-/
import Omnisemantics.Hprop

namespace Omni

open Fmap

/-! # Definitions -/

/-! ## Big-step judgment -/

/-- `big s t s' v`: some execution of `(s,t)` reaches the final configuration `(s',v)`. -/
inductive big : state → trm → state → val → Prop
  | big_val {s} {v : val} :
      big s (trm_val v) s v
  | big_fix {s f x t1} :
      big s (trm_fix f x t1) s (val_fix f x t1)
  | big_app_fix {s1 s2} {v1 v2 : val} {f x t1 v} :
      v1 = val_fix f x t1 →
      big s1 (subst x v2 (subst f v1 t1)) s2 v →
      big s1 (trm_app v1 v2) s2 v
  | big_let {s1 s2 s3 x t1 t2 v1 r} :
      big s1 t1 s2 v1 →
      big s2 (subst x v1 t2) s3 r →
      big s1 (trm_let x t1 t2) s3 r
  | big_if {s1 s2} {b : Bool} {v t1 t2} :
      big s1 (if b then t1 else t2) s2 v →
      big s1 (trm_if (val_bool b) t1 t2) s2 v
  | big_div {s} {n1 n2 : ℤ} :
      n2 ≠ 0 →
      big s (trm_app (trm_app (val_prim val_div) (val_int n1)) (val_int n2)) s
        (val_int (Int.tdiv n1 n2))
  | big_rand {s} {n n1 : ℤ} :
      0 ≤ n1 ∧ n1 < n →
      big s (trm_app (val_prim val_rand) (val_int n)) s (val_int n1)
  | big_ref {s} {v : val} {p} :
      ¬ indom s p →
      big s (trm_app (val_prim val_ref) v) (update s p v) (val_loc p)
  | big_get {s p} :
      indom s p →
      big s (trm_app (val_prim val_get) (val_loc p)) s (read s p)
  | big_set {s p} {v : val} :
      indom s p →
      big s (trm_app (trm_app (val_prim val_set) (val_loc p)) v) (update s p v) val_unit
  | big_free {s p} :
      indom s p →
      big s (trm_app (val_prim val_free) (val_loc p)) (remove s p) val_unit

export big (big_val big_fix big_app_fix big_let big_if big_div big_rand big_ref big_get big_set
  big_free)

/-! ## Coinductive big-step -/

/-- `codiv s t`: some execution of `(s,t)` diverges. Defined coinductively, using `big`.
Reference: Leroy and Grall, *Coinductive big-step operational semantics*, ESOP 2006. -/
coinductive codiv : state → trm → Prop
  | codiv_app_fix {s1} {v1 v2 : val} {f x t1} :
      v1 = val_fix f x t1 →
      codiv s1 (subst x v2 (subst f v1 t1)) →
      codiv s1 (trm_app v1 v2)
  | codiv_let_ctx {s1 x t1 t2} :
      codiv s1 t1 →
      codiv s1 (trm_let x t1 t2)
  | codiv_let {s1 s2 x t1 t2 v1} :
      big s1 t1 s2 v1 →
      codiv s2 (subst x v1 t2) →
      codiv s1 (trm_let x t1 t2)
  | codiv_if {s1} {b : Bool} {t1 t2} :
      codiv s1 (if b then t1 else t2) →
      codiv s1 (trm_if (val_bool b) t1 t2)

export codiv (codiv_app_fix codiv_let_ctx codiv_let codiv_if)

theorem codiv.coind (pred : state → trm → Prop)
    (h : ∀ s t, pred s t → codiv._functor pred s t) :
    ∀ s t, pred s t → codiv s t :=
  codiv.coinduct pred fun s t hp => (codiv._functor.existential_equiv pred s t).1 (h s t hp)

end Omni
