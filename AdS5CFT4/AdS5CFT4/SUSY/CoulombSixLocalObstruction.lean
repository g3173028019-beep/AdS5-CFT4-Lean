import AdS5CFT4.SUSY.CoulombSixHelicityDegree
import Mathlib.Algebra.Polynomial.Roots
/-! Genuine polynomial locality obstruction in the selected
MHV sector: any local supersymmetric partner amplitude
forces a fourth power of the moving angle minor as a divisor.
An amplitude of shift degree at most three must therefore
vanish. This is an independent polynomial proof of the
source arXiv:1505.07093 §2.1 (F⁶ and D²F⁶). -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open Finset Polynomial
open scoped Classical BigOperators

lemma affine_nonzero (a b:ℂ) (H:b≠0):Set.Infinite {z:ℂ|(C b*X+C a:Polynomial ℂ).eval z≠0}:=by
  let f:ℕ→ℂ:=fun n=>-a/b+(n+1:ℕ)
  have F:Function.Injective f:=by
    intro n m E
    have J:((n+1:ℕ):ℂ)=(m+1:ℕ):=by
      change -a/b+((n+1:ℕ):ℂ)=-a/b+((m+1:ℕ):ℂ) at E
      exact add_left_cancel E
    exact Nat.add_right_cancel (by exact_mod_cast J)
  apply (Set.infinite_range_of_injective F).mono
  rintro z ⟨n,rfl⟩
  change (C b*X+C a:Polynomial ℂ).eval (f n)≠0
  simp only [eval_add,eval_mul,eval_C,eval_X,f]
  have E:b*(-a/b+((n+1:ℕ):ℂ))+a=b*((n+1:ℕ):ℂ):=by field_simp;ring
  rw [E]
  exact mul_ne_zero H (by exact_mod_cast (Nat.succ_ne_zero n))

theorem no_degree_three (a b c:ℂ) (hb:b≠0) (hc:c≠0) (P Q:Polynomial ℂ)
    (D:P.natDegree≤3)
    (H:∀z:ℂ,(C b*X+C a:Polynomial ℂ).eval z≠0 →
      c^4*P.eval z=((C b*X+C a:Polynomial ℂ).eval z)^4*Q.eval z):
    P=0 := by
  let L:Polynomial ℂ:=C b*X+C a
  have E:C (c^4)*P=L^4*Q := by
    apply eq_of_infinite_eval_eq
    apply (affine_nonzero a b hb).mono
    intro z hz
    change eval z (C (c^4)*P)=eval z (L^4*Q)
    simpa only [eval_mul,eval_C,eval_pow,L] using H z hz
  by_contra P0
  have C0:C (c^4)≠0:=C_ne_zero.mpr (pow_ne_zero _ hc)
  have Ld:L.natDegree=1:=natDegree_linear hb
  have L0:L≠0:=by intro H;rw [H,natDegree_zero] at Ld;omega
  have Q0:Q≠0:=by
    intro Qz
    rw [Qz,mul_zero] at E
    exact (mul_ne_zero C0 P0) E
  have W:=congrArg natDegree E
  rw [natDegree_mul C0 P0,natDegree_C,natDegree_mul (pow_ne_zero _ L0) Q0,natDegree_pow,Ld] at W
  omega

theorem actual_MHV_obstruction (u v:S) (ξ:Weyl)
    (Hb:affineSlope u v ξ 0 1≠0) (Hc:bracket u 2 3≠0)
    (P Q:Polynomial ℂ) (D:P.natDegree≤3)
    (W:∀z:ℂ,bracket (shift u v ξ z) 0 1≠0 → ∃c:ℂ,
      P.eval z=gluonComponent 0 1 (c • delta8Grade (shift u v ξ z)) ∧
      Q.eval z=gluonComponent 2 3 (c • delta8Grade (shift u v ξ z))):
    P=0 := by
  apply no_degree_three (bracket u 0 1) (affineSlope u v ξ 0 1) (bracket u 2 3) Hb Hc P Q D
  intro z H
  have E:(C (affineSlope u v ξ 0 1)*X+C (bracket u 0 1):Polynomial ℂ).eval z=
      bracket (shift u v ξ z) 0 1:=anglePoly_eval u v ξ (0,1) z
  obtain ⟨c,A,B⟩:=W z (E ▸ H)
  rw [E,A,B,dressed_gluon_component,dressed_gluon_component,unshifted_23]
  ring

theorem local_Fsix_D2F6_absent {I:Type*} [Fintype I] (p:ℕ) (Hp:p≤1) (u v:S)
    (H:bracket u 0 1≠0) (J:bracket u 2 3≠0) (K:bracket v 1 5≠0∨bracket v 5 0≠0)
    (c:I→ℂ) (t:I→LocalTerm) (phys:∀i,physicalTerm p (t i))
    (W:∀ξ:Weyl,∃Q:Polynomial ℂ,∀z:ℂ,
      bracket (shift u v ξ z) 0 1≠0 → ∃a:ℂ,
      (shiftedLocal u v ξ c t).eval z=gluonComponent 0 1 (a • delta8Grade (shift u v ξ z)) ∧
      Q.eval z=gluonComponent 2 3 (a • delta8Grade (shift u v ξ z))):
    ∃ξ:Weyl,shiftedLocal u v ξ c t=0 := by
  obtain ⟨ξ,S⟩:=nonzero_slope_exists u v H K
  obtain ⟨Q,T⟩:=W ξ
  refine ⟨ξ,actual_MHV_obstruction u v ξ S J _ Q ?_ T⟩
  have E:=exact_local_degree p u v ξ c t phys
  omega

#print axioms no_degree_three
#print axioms actual_MHV_obstruction
#print axioms local_Fsix_D2F6_absent
end AdS5CFT4.SUSY.Ward.CoulombSix
