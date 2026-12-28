import AdS5CFT4.Moduli.LLMProbeKernelSquare
/-! Bounded arbitrary real LLM plane filling and the true L² kernel
comparison. Kept independent of the fermion measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Filter
lemma weighted_square_kernel_bound(q:ℂ→ℝ)(hq:Continuous q)(q0:∀p,0≤q p)(q1:∀p,q p≤1)
 (w:ℂ){y:ℝ}(hy:0<y):
 (∫p:ℂ,(K y (w-p))^2*q p)≤1/(3*π*y^2):=by
 let F(p:ℂ):ℝ:=(K y (w-p))^2
 have J:Integrable F:=by
  unfold F
  exact (square_kernel_int hy).comp_sub_left w
 have B:∀ᵐ p:ℂ,‖q p‖≤1:=Eventually.of_forall (fun p=>by
  rw [Real.norm_eq_abs,abs_of_nonneg (q0 p)]
  exact q1 p)
 have I:Integrable (fun p=>F p*q p):=J.mul_bdd hq.aestronglyMeasurable B
 have H(p:ℂ):F p*q p≤F p:=mul_le_of_le_one_right (sq_nonneg _) (q1 p)
 change (∫p:ℂ,F p*q p)≤_
 calc
  _≤∫p:ℂ,F p:=integral_mono I J H
  _=∫p:ℂ,(K y p)^2:=integral_sub_left_eq_self (fun p:ℂ=>(K y p)^2) volume w
  _=_:=square_kernel_exact hy
#print axioms weighted_square_kernel_bound
end AdS5CFT4.Moduli.LLM.Probe
