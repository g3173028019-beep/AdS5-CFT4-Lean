import AdS5CFT4.Gauge.RNHelicalMass
/-! Exact rational BF certificates for the canonical extremal
AdS2 × R3 pencil of E=2√6, AdS5 radius one. Let γ=2√3 α, k=√2 q.
The polynomial at m²=−b admits explicit positive sum-of-squares
decompositions, replacing a numerical minimization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real
def electric:ℝ:=2*sqrt 6
def coupling(γ:ℝ):ℝ:=γ/(2*sqrt 3)
def momentum(q:ℝ):ℝ:=sqrt 2*q
def bfPolynomial(γ b q:ℝ):ℝ:=(2*q^2+b)*(2*q^2+8*γ*q+b)+24*b
theorem electric_square:electric^2=24:=by unfold electric;rw [mul_pow,sq_sqrt (by norm_num:0≤(6:ℝ))];norm_num
theorem momentum_square(q:ℝ):(momentum q)^2=2*q^2:=by unfold momentum;rw [mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ))]
theorem CS_value(γ q:ℝ):cs electric (coupling γ) (momentum q)=8*γ*q:=by
  unfold cs electric coupling momentum
  rw [show (6:ℝ)=2*3 by norm_num,sqrt_mul (by norm_num:0≤(2:ℝ))]
  field_simp [(sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne']
  rw [sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring
theorem shifted_polynomial(γ b q:ℝ):
    shiftedDet electric (coupling γ) (momentum q) b=bfPolynomial γ b q:=by
  rw [shiftedDet,momentum_square,CS_value,electric_square];rfl
theorem sugra_margin_certificate(q:ℝ):
    bfPolynomial 1 (297/100) q=
      4*(q+8/3)^2*(q-2/3)^2+
      (2273/225)*(q+8/3-565/6819)^2+28985617/1841130000:=by
  unfold bfPolynomial
  ring
theorem sugra_uniform_margin(q:ℝ): -(297/100:ℝ)<lowerMass electric (coupling 1) (momentum q):=by
  apply strict_shifted_mass (by norm_num)
  rw [shifted_polynomial,sugra_margin_certificate]
  positivity
theorem sugra_BF_gap (q:ℝ):1/400<1/4+lowerMass electric (coupling 1) (momentum q)/12:=by
  linarith [sugra_uniform_margin q]
theorem below_critical_certificate(q:ℝ):
    bfPolynomial (627/625) 3 q=
      4*(q+8/3)^2*(q+8/3-6238/1875)^2+
      (35096924/3515625)*(q+8/3-1193125/26322693)^2+116964551/88839088875:=by
  unfold bfPolynomial;ring
theorem lower_bracket_nonnegative {γ:ℝ}(A:0≤γ)(B:γ≤627/625)(q:ℝ):0<bfPolynomial γ 3 q:=by
  by_cases Q:0≤q
  · unfold bfPolynomial
    positivity
  · have P:bfPolynomial (627/625) 3 q≤bfPolynomial γ 3 q:=by
      have H:8*(627/625:ℝ)*q≤8*γ*q:=by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr B) (le_of_not_ge Q)]
      unfold bfPolynomial
      apply add_le_add <;> try rfl
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have H:0<bfPolynomial (627/625) 3 q:=by rw [below_critical_certificate];positivity
    exact H.trans_le P
theorem ratio_reflect(γ b q:ℝ):bfPolynomial γ b q=bfPolynomial (-γ) b (-q):=by unfold bfPolynomial;ring
theorem rational_stable_interval {γ:ℝ}(H:|γ|≤627/625)(q:ℝ):
    -3<lowerMass electric (coupling γ) (momentum q):=by
  apply strict_shifted_mass (by norm_num)
  rw [shifted_polynomial]
  rcases le_total 0 γ with A|A
  · exact lower_bracket_nonnegative A (by rwa [abs_of_nonneg A] at H) q
  · rw [ratio_reflect]
    exact lower_bracket_nonnegative (neg_nonneg.mpr A) (by rwa [abs_of_nonpos A] at H) (-q)
theorem above_upper_witness:bfPolynomial (10033/10000) 3 (-(8/3))= -(151/10125:ℝ):=by
  unfold bfPolynomial;norm_num
theorem rational_unstable_interval {γ:ℝ}(H:10033/10000≤|γ|):
    ∃q:ℝ,lowerMass electric (coupling γ) (momentum q)< -3:=by
  have W:∀g:ℝ,10033/10000≤g→bfPolynomial g 3 (-(8/3))<0:=by
    intro g G
    have M:bfPolynomial g 3 (-(8/3))≤bfPolynomial (10033/10000) 3 (-(8/3)):=by
      unfold bfPolynomial
      apply add_le_add <;> try rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [above_upper_witness] at M
    linarith
  rcases le_total 0 γ with A|A
  · refine ⟨-(8/3),negative_shifted_mass ?_⟩
    rw [shifted_polynomial,abs_of_nonneg A] at *
    exact W γ H
  · refine ⟨8/3,negative_shifted_mass ?_⟩
    rw [shifted_polynomial,ratio_reflect]
    rw [abs_of_nonpos A] at H
    exact W (-γ) H
#print axioms sugra_BF_gap
#print axioms rational_stable_interval
#print axioms rational_unstable_interval
end AdS5CFT4.Gauge.RNHelical
