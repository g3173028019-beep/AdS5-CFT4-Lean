import AdS5CFT4.Moduli.CoulombRegulatedCubicKernel
import AdS5CFT4.Moduli.CoulombRegulatedDetCubic
import AdS5CFT4.Moduli.CoulombRegulatedLogLimit
/-! Through cubic order the common finite-regulator N=4 W multiplet
determinant really cancels. This means fourth order is the first
possible nontrivial curvature insertion, not an asserted full F4
functional or nonperturbative moduli-space result. -/
noncomputable section
open Matrix Polynomial BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ:Type*}[Fintype κ][DecidableEq κ]
theorem actual_quartic_det_residual(R:Curv κ)(hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],detJet (vectorInsertion R)^2-detJet (fermionInsertion R)=X^4*P:=by
 have ⟨v,f⟩:=actual_weighted_linear R hd
 have T:=actual_ordered_cubic R R R hs hs hs
 have V:=detJet_cubic_tracefree (vectorInsertion R) v
 have F:=detJet_cubic_tracefree (fermionInsertion R) f
 rw [T] at F
 have W:2*(detJet (vectorInsertion R)).coeff 3=(detJet (fermionInsertion R)).coeff 3:=by
  linear_combination (2*V-F)/3
 have H3:(X:ℂ[X])^3 ∣ detJet (vectorInsertion R)^2-detJet (fermionInsertion R):=
  actual_cubic_det_residual R hs hd
 have Hsmall:=Polynomial.X_pow_dvd_iff.mp H3
 change (X:ℂ[X])^4 ∣ detJet (vectorInsertion R)^2-detJet (fermionInsertion R)
 rw [Polynomial.X_pow_dvd_iff]
 intro d hd'
 by_cases h:d<3
 · exact Hsmall d h
 have E:d=3:=by omega
 subst d
 rw [pow_two,Polynomial.coeff_sub,coeff_mul_three,detJet_const,detJet_linear,v]
 simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add]
 linear_combination W
theorem actual_gaussian_first_possible_quartic(K J:Mode κ)(R:Curv κ)(h:K*J=1)
 (hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],∀ t:ℂ,(vectorOp K R t).det^2-K.det^4*(fermionOp K R t).det=
  K.det^20*(t^4*P.eval t):=by
 obtain ⟨P,hP⟩:=actual_quartic_det_residual (leftCurv J R) (left_skew J R hs) (left_diag J R hd)
 refine ⟨P,?_⟩
 intro t
 have E:=congrArg (Polynomial.eval t) hP
 simp only [eval_sub,eval_pow,eval_mul,eval_X] at E
 rw [vector_det K J R t h,fermion_det K J R t h]
 rw [show (K.det^10*(detJet (vectorInsertion (leftCurv J R))).eval t)^2-
    K.det^4*(K.det^16*(detJet (fermionInsertion (leftCurv J R))).eval t)=
    K.det^20*((detJet (vectorInsertion (leftCurv J R))).eval t^2-
      (detJet (fermionInsertion (leftCurv J R))).eval t) by ring,E]
theorem actual_log_first_possible_quartic(J:Mode κ)(R:Curv κ)
 (hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],∀ t:ℂ,
  (detJet (fermionInsertion (leftCurv J R))).eval t≠0 →
  ‖t^4*P.eval t/(detJet (fermionInsertion (leftCurv J R))).eval t‖≤1/2 →
  ‖Complex.log (((detJet (vectorInsertion (leftCurv J R))).eval t)^2/
       (detJet (fermionInsertion (leftCurv J R))).eval t)‖≤
  (3/2:ℝ)*‖t^4*P.eval t/(detJet (fermionInsertion (leftCurv J R))).eval t‖:=by
 obtain ⟨P,hP⟩:=actual_quartic_det_residual _ (left_skew J R hs) (left_diag J R hd)
 exact ⟨P,poly_ratio_log_bound _ _ P hP⟩
#print axioms actual_gaussian_first_possible_quartic
#print axioms actual_log_first_possible_quartic
end AdS5CFT4.Moduli.RegulatedW
