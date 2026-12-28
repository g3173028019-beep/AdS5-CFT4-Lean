import AdS5CFT4.Localization.DefectBootstrapPower
import AdS5CFT4.Localization.DefectBootstrapSpectral
/-! Explicit selected-state upper bounds using the genuine elementary
half-interval power integrals. The dependence on Δ−1 is especially
visible near the unitarity threshold, with no numerical integral. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.DefectBootstrap

theorem elementary_OPE_bounds (δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0  ≤  a i)
  (S1:Summable (fun i↦a i*(-I1 (δ i))))(S2:Summable (fun i↦a i*I2 (δ i)))
  (R1 R2:ℝ)(H1:R1=spectral1 δ a)(H2:R2= -spectral2 δ a)(i:ℕ):
    a i  ≤  R1*((δ i-1)^2*δ i)/(1/2:ℝ)^(δ i-1) ∧
    a i  ≤  (-R2)*((δ i-1)*δ i*(δ i+1))/(1/2:ℝ)^(δ i):=by
  have P:0<δ i-1:=by linarith [D i]
  have Q:0<δ i:=by linarith [D i]
  have X:0<(1/2:ℝ)^(δ i-1):=by positivity
  have Y:0<(1/2:ℝ)^(δ i):=by positivity
  constructor
  · have U:a i*(-I1 (δ i))  ≤  R1:=by
      rw [H1]
      exact S1.le_tsum i (fun j _↦mul_nonneg (A j) (neg_nonneg.mpr (I1_negative (D j)).le))
    have L: a i*((1/2:ℝ)^(δ i-1)/((δ i-1)^2*δ i)) ≤ R1:=
      (mul_le_mul_of_nonneg_left (I1_lower (D i)) (A i)).trans U
    apply (le_div_iff₀ X).2
    have E:0<(δ i-1)^2*δ i:=by positivity
    have K:= (div_le_iff₀ E).mp (show a i*(1/2:ℝ)^(δ i-1)/((δ i-1)^2*δ i)  ≤  R1 by simpa [mul_div_assoc] using L)
    exact K
  · have U:a i*I2 (δ i)  ≤  -R2:=by
      rw [H2,neg_neg]
      exact S2.le_tsum i (fun j _↦mul_nonneg (A j) (I2_positive (D j)).le)
    have L: a i*((1/2:ℝ)^(δ i)/((δ i-1)*δ i*(δ i+1)))  ≤  -R2:=
      (mul_le_mul_of_nonneg_left (I2_lower (D i)) (A i)).trans U
    apply (le_div_iff₀ Y).2
    have E:0<(δ i-1)*δ i*(δ i+1):=by positivity
    exact (div_le_iff₀ E).mp (show a i*(1/2:ℝ)^(δ i)/((δ i-1)*δ i*(δ i+1))  ≤  -R2 by simpa [mul_div_assoc] using L)
#print axioms elementary_OPE_bounds
end AdS5CFT4.Localization.DefectBootstrap
