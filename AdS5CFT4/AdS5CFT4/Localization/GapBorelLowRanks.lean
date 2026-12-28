import AdS5CFT4.Localization.GapBorelKernel
import AdS5CFT4.Localization.DGWRankExamples
/-! # Independent low-rank check of the direct Borel construction
Compute the actual finite Hermite kernel at ranks two and three,
integrate the genuine centre Gaussian, and compare the resulting
rational functions to the independently defined Jacobi B₂, B₃.
No fit of perturbative coefficients.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Polynomial
open scoped NNReal
namespace AdS5CFT4.Localization.GapBorel
open JointHermite WilsonMultiplicative HermiteKernel

theorem H1:hermiteR 1=X:=by rw [hermiteR_raise];simp
theorem H2:hermiteR 2=X^2-1:=by rw [hermiteR_raise,H1];simp;ring

theorem kernel2(x y:ℝ):kernel 2 x y=1+x*y:=by
  norm_num [kernel,Finset.sum_range_succ,basisTerm,hfun,hermiteR_zero,H1]

theorem kernel3(x y:ℝ):
    kernel 3 x y=1+x*y+(x^2-1)*(y^2-1)/2:=by
  rw [kernel,Finset.sum_range_succ]
  change kernel 2 x y+basisTerm 2 x y=_
  rw [kernel2]
  norm_num [basisTerm,hfun,H2]

theorem pair2(z c:ℝ):
    pairKernel 2 ((c+z)/2) ((c-z)/2)=z^2:=by
  unfold pairKernel
  simp_rw [kernel2];ring

theorem pair3(z c:ℝ):
    pairKernel 3 ((c+z)/2) ((c-z)/2)=
      (z^6-8*z^4+48*z^2+(24*z^2-2*z^4)*c^2+z^2*c^4)/32:=by
  unfold pairKernel
  simp_rw [kernel3]
  ring

theorem moment4:(∫c:ℝ,c^4 ∂gaussianReal 0 2)=12:=by
  have S:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  have M:stdGaussian.map (fun x:ℝ↦sqrt 2*x)=gaussianReal 0 2:=by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact S
  have A:tiltedMoment 2 0=1:=by simpa using tiltedMoment_recurrence 0 0
  have B:tiltedMoment 4 0=3:=by simpa [A] using tiltedMoment_recurrence 2 0
  have C:(∫c:ℝ,c^4 ∂stdGaussian)=3:=by simpa [tiltedMoment] using B
  rw [←M,integral_map (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul,C,show sqrt (2:ℝ)^4=(sqrt (2:ℝ)^2)^2 by ring,S]
  · norm_num
  · fun_prop

theorem P2_exact:gapPolynomial 2=X^2:=by
  apply Polynomial.funext
  intro z
  rw [actual_gap_polynomial]
  simp_rw [pair2]
  simp

theorem P3_exact:gapPolynomial 3=(C (1/32))*(X^6-C 12*X^4+C 108*X^2):=by
  apply Polynomial.funext
  intro z
  rw [actual_gap_polynomial]
  simp_rw [pair3]
  have A:Integrable (fun c:ℝ↦(z^6-8*z^4+48*z^2)+(24*z^2-2*z^4)*c^2)
      (gaussianReal 0 2):=(integrable_const _).add ((DGWThreeGap.power_integrable 2 2).const_mul _)
  have B:Integrable (fun c:ℝ↦z^2*c^4) (gaussianReal 0 2):=
    (DGWThreeGap.power_integrable 2 4).const_mul _
  rw [integral_div,integral_add A B,integral_add (integrable_const _)
    ((DGWThreeGap.power_integrable 2 2).const_mul _),integral_const_mul,integral_const_mul,
    DGWThreeGap.variance,moment4]
  simp
  ring

theorem generated2{t:ℝ}(T:0 ≤ t):generatedB 0 t=DGWRankPolynomial.B 2 t:=by
  unfold generatedB indices c
  change 3/2*(∑h∈range ((gapPolynomial 2).natDegree+1),
      (gapPolynomial 2).coeff (2*h)*4^h*D h t)=_
  rw [P2_exact,natDegree_X_pow,DGWRankExamples.B2]
  norm_num [Finset.sum_range_succ,D,K,DGWLattice.B₂,Polynomial.coeff_X_pow]
  field_simp [show 1+t≠0 by positivity] <;>ring

theorem P3_degree:((C (1/32))*(X^6-C 12*X^4+C 108*X^2):ℝ[X]).natDegree=6:=by
  compute_degree!

theorem generated3{t:ℝ}(T:0 ≤ t):generatedB 1 t=DGWRankPolynomial.B 3 t:=by
  unfold generatedB indices c
  change 3/2*(∑h∈range ((gapPolynomial 3).natDegree+1),
      (gapPolynomial 3).coeff (2*h)*4^h*D h t)=_
  rw [P3_exact,P3_degree,DGWRankExamples.B3]
  norm_num [Finset.sum_range_succ,Polynomial.coeff_C_mul,
    Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow]
  simp only [D,K]
  field_simp [show 1+t≠0 by positivity] <;>ring
#print axioms generated2
#print axioms generated3
end AdS5CFT4.Localization.GapBorel
