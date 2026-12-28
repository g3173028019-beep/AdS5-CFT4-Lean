import AdS5CFT4.Moduli.CoulombRegulatedDetCancellation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! Actual logarithm near the normalized determinant identity.
The finite polynomial residual gives a directly quantified local bound
on the principal complex logarithm; no continuum determinant branch
or Pfaffian phase enters. -/
noncomputable section
open Matrix Polynomial BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
theorem poly_ratio_log_bound{a:ℕ}(p q P:ℂ[X])(h:p^2-q=X^a*P)(t:ℂ)
 (hq:q.eval t≠0)(hr:‖t^a*P.eval t/q.eval t‖≤1/2):
 ‖Complex.log ((p.eval t)^2/q.eval t)‖≤(3/2:ℝ)*‖t^a*P.eval t/q.eval t‖:=by
 have E:=congrArg (Polynomial.eval t) h
 simp only [eval_sub,eval_pow,eval_mul,eval_X] at E
 have H:(p.eval t)^2/q.eval t=1+t^a*P.eval t/q.eval t:=by
  apply (div_eq_iff hq).mpr
  rw [add_mul,one_mul,div_mul_cancel₀ _ hq]
  linear_combination E
 rw [H]
 exact Complex.norm_log_one_add_half_le_self hr
variable {κ:Type*}[Fintype κ][DecidableEq κ]
theorem actual_normalized_log_bound(J:Mode κ)(R:Curv κ)
 (hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],∀ t:ℂ,
  (detJet (fermionInsertion (leftCurv J R))).eval t≠0 →
  ‖t^3*P.eval t/(detJet (fermionInsertion (leftCurv J R))).eval t‖≤1/2 →
  ‖Complex.log (((detJet (vectorInsertion (leftCurv J R))).eval t)^2/
       (detJet (fermionInsertion (leftCurv J R))).eval t)‖≤
  (3/2:ℝ)*‖t^3*P.eval t/(detJet (fermionInsertion (leftCurv J R))).eval t‖:=by
 obtain ⟨P,hP⟩:=actual_cubic_det_residual _ (left_skew J R hs) (left_diag J R hd)
 exact ⟨P,poly_ratio_log_bound _ _ P hP⟩
#print axioms actual_normalized_log_bound
end AdS5CFT4.Moduli.RegulatedW
