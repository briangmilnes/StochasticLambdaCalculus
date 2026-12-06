(* RESULT: SUCCEEDS — the Rocq kernel accepts a proof of False from the Parameter
   [omnismall_equiv_red] of ln/STLC_Ref_Soundness_OmniSmall.v (line 82).
   EVIDENCE: coqc exits 0; [Print Assumptions] lists [omnismall_equiv_red] and TLC's
   prop_ext, fun_ext_dep, indefinite_description.
   DATE: 2026-12-05. Coq 8.20.1, TLC (opam coq-tlc 20260120),
   formalmetacoq submodule commit 1308fc39.

   Run from this directory:
     coqc -R ../../RocqDevelopments/formalmetacoq/ln Top STLC_Ref_OmniSmall_Inconsistent.v

   Why: [omnismall_app_1] has no [term t2] premise, but [red_app_1] has one; so
   (trm_app (trm_rand (trm_int 0)) (trm_bvar 0), empty) satisfies [omnismall] (inner
   [omnismall_rand] also has no [sto_ok] premise) and has no reduction step. The Lean port,
   omnisemantics/Omnisemantics/Models/STLC/STLC_Ref_Soundness_OmniSmall.lean, proves
   [omnismall_equiv_red] with the extra hypotheses [term c.1] and [sto_ok c.2]. *)

From TLC Require Import LibLN.
Require Import Top.STLC_Ref_Soundness_Common Top.STLC_Ref_Soundness_OmniSmall.

Lemma omnismall_equiv_red_inconsistent : False.
Proof.
  set (c := (trm_app (trm_rand (trm_int 0)) (trm_bvar 0), (empty : sto))).
  assert (M : omnismall c (fun _ => True)).
  { unfold c. apply omnismall_app_1 with (P1 := fun _ => True).
    { apply omnismall_rand. intros. exact I. }
    { intros. exact I. } }
  apply omnismall_equiv_red in M. destruct M as [[c' R] _].
  unfold c in R. inversion R; subst.
  { match goal with H: term (trm_bvar _) |- _ => inversion H end. }
  { match goal with H: value (trm_rand _) |- _ => inversion H end. }
Qed.

Print Assumptions omnismall_equiv_red_inconsistent.
