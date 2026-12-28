import AdS5CFT4.Localization.LargeChargeRadialCosine
/-! The actual heavy-state cosine deficit is nonnegative. The
normalized Gaussian mass is one and the true first radial moment
bounds the deficit by (a+2)c²/2 uniformly in all j≥1. This is the
domination used in the independent Barnes curvature integral. -/
noncomputable section
open Real MeasureTheory Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel MassLocal JanusGaugeFrame
lemma density_nonneg{N:ℕ}(N2:1<N)(j:ℕ)(u:SU N):0 ≤ stateDensity j u:=by
  unfold stateDensity;positivity [normalizer_pos N2 j]
lemma density_term{N:ℕ}(j:ℕ)(u:SU N):stateDensity j u=measuredTerm 1 j 0 u:=by
  unfold measuredTerm stateDensity integrand polynomialTest
  simp
  ring
lemma density_int{N:ℕ}(N2:1<N)(j:ℕ):Integrable (stateDensity (N:=N) j):=by
  rw [show stateDensity (N:=N) j=measuredTerm 1 j 0 from funext (density_term j)]
  exact measure_term_int N2 1 j 0
lemma density_mass{N:ℕ}(N2:1<N)(j:ℕ):(∫u:SU N,stateDensity j u)=1:=by
  simp_rw [density_term]
  rw [measure_term_actual N2]
  unfold term actualMoment
  simp only [one_pow,pow_zero,one_mul,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [radial_read_sq,div_self (hpos N2 j).ne']
lemma char_int{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):Integrable (fun u:SU N↦stateDensity j u*charTest c j u):=by
  apply Integrable.mono' (density_int N2 j)
  · unfold stateDensity charTest
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · exact Eventually.of_forall (fun u↦by
      rw [norm_mul,Real.norm_of_nonneg (density_nonneg N2 j u),Real.norm_eq_abs,charTest]
      exact mul_le_of_le_one_right (density_nonneg N2 j u) (Real.abs_cos_le_one _))
def loss{N:ℕ}(c:ℝ)(j:ℕ):ℝ:=∫u:SU N,stateDensity j u*(1-charTest c j u)
lemma loss_int{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):Integrable (fun u:SU N↦stateDensity j u*(1-charTest c j u)):=by
  simp_rw [mul_sub,mul_one];exact (density_int N2 j).sub (char_int N2 c j)
lemma loss_value{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):loss (N:=N) c j=1-charMoment (N:=N) c j:=by
  unfold loss charMoment
  simp_rw [mul_sub,mul_one]
  rw [integral_sub (density_int N2 j) (char_int N2 c j),density_mass N2 j]
lemma loss_nonneg{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):0 ≤ loss (N:=N) c j:=
  integral_nonneg (fun u↦mul_nonneg (density_nonneg N2 j u) (sub_nonneg.2 (Real.cos_le_one _)))
lemma first_term{N:ℕ}(j:ℕ)(u:SU N):stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2)=2*measuredTerm 1 j 1 u:=by
  unfold stateDensity measuredTerm polynomialTest integrand
  norm_num
  ring
lemma first_int{N:ℕ}(N2:1<N)(j:ℕ):Integrable (fun u:SU N↦stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2)):=by
  simp_rw [first_term];exact (measure_term_int N2 1 j 1).const_mul _
lemma first_value{N:ℕ}(N2:1<N)(j:ℕ):
    (∫u:SU N,stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2))=actualMoment N2 j 1:=by
  simp_rw [first_term]
  rw [integral_const_mul,measure_term_actual N2]
  unfold term;norm_num;ring
lemma first_bound{N:ℕ}(N2:1<N){j:ℕ}(J:0<j):actualMoment N2 j 1 ≤ shape N+2:=by
  have A:=shape_positive N2
  have J':(1:ℝ) ≤ j:=by exact_mod_cast J
  have J0:(j:ℝ)≠0:=by positivity
  unfold actualMoment
  rw [pow_one,mul_assoc,radial_read_C,radial_state_mean N2,mul_div_assoc,mul_div_cancel_right₀ _ (hpos N2 j).ne']
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg A.le (sub_nonneg.2 J')]
theorem loss_bound{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    loss (N:=N) c j ≤ (shape N+2)*c^2/2:=by
  have E(u:SU N):stateDensity j u*(1-charTest c j u) ≤ 
      (c^2/2)*(stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2)):=by
    have H:=Real.one_sub_sq_div_two_le_cos (x:=c*sqrt (((j:ℝ)⁻¹)*‖u‖^2))
    unfold charTest
    have K:1-cos (c*sqrt (((j:ℝ)⁻¹)*‖u‖^2)) ≤ c^2*(((j:ℝ)⁻¹)*‖u‖^2)/2:=by
      rw [mul_pow,sq_sqrt (by positivity)] at H
      linarith
    have L:=mul_le_mul_of_nonneg_left K (density_nonneg N2 j u)
    convert L using 1 <;> ring
  calc _ ≤ ∫u:SU N,(c^2/2)*(stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2)):=
      integral_mono (loss_int N2 c j) ((first_int N2 j).const_mul _) E
    _ ≤ _:=by
      rw [integral_const_mul,first_value N2]
      nlinarith [mul_le_mul_of_nonneg_left (first_bound N2 J) (show 0 ≤ c^2/2 by positivity)]
lemma loss_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (loss (N:=N) c) atTop (𝓝 (1-besselJ c)):=by
  rw [show loss (N:=N) c=(fun j:ℕ↦1-charMoment (N:=N) c j) from funext (loss_value N2 c)]
  exact tendsto_const_nhds.sub (char_limit N2 c)
#print axioms loss_bound
#print axioms loss_limit
end AdS5CFT4.Localization.LargeChargeRadial
