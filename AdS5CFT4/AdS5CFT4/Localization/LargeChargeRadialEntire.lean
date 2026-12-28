import AdS5CFT4.Localization.LargeChargeRadialMajorant
/-! The entire hyperbolic-cosine readout is an actual measured
tracefree Hermitian Gaussian integral in the normalized radial
heavy state. Exchange of Taylor sum and physical integral is
justified by the uniform positive factorial majorant. -/
noncomputable section
open Real MeasureTheory Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel MassLocal JanusGaugeFrame
def normalizer(N j:ℕ):ℝ:=raw N 0 1*h (shape N) j
lemma normalizer_pos{N:ℕ}(N2:1<N)(j:ℕ):0<normalizer N j:=
  mul_pos (raw_positive N2 0 (by norm_num)) (hpos N2 j)
def stateDensity{N:ℕ}(j:ℕ)(u:SU N):ℝ:=
  ((Lp N j).eval (‖u‖^2))^2*exp (-‖u‖^2)/normalizer N j
def actualTest{N:ℕ}(c:ℝ)(j:ℕ)(u:SU N):ℝ:=
  cosh (c*sqrt (((j:ℝ)⁻¹)*‖u‖^2))
def polynomialTest(N j p:ℕ):ℝ[X]:=(C ((j:ℝ)⁻¹)*X)^p*(Lp N j)^2
def measuredTerm{N:ℕ}(c:ℝ)(j p:ℕ)(u:SU N):ℝ:=
  (c^(2*p)/((2*p).factorial:ℝ)/normalizer N j)*integrand 1 (polynomialTest N j p) u
lemma measure_term_int{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):Integrable (measuredTerm (N:=N) c j p):=
  (integrable_poly N2 (by norm_num : 0<(1:ℝ)) _).const_mul _
lemma measure_term_nonneg{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ)(u:SU N):0 ≤ measuredTerm c j p u:=by
  have P:0 ≤ c^(2*p):=by rw [pow_mul];positivity
  unfold measuredTerm integrand polynomialTest
  simp
  positivity [normalizer_pos N2 j]
lemma measure_term_actual{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):
    (∫u:SU N,measuredTerm c j p u)=term N2 c j p:=by
  unfold measuredTerm
  rw [integral_const_mul]
  unfold term actualMoment
  change c^(2*p)/(↑(2*p).factorial)/normalizer N j*(∫u:SU N,integrand 1 (polynomialTest N j p) u)=
    c^(2*p)*(measured 1 (polynomialTest N j p)/h (shape N) j)/↑(2*p).factorial
  unfold measured normalizer
  ring
lemma actual_point_series{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ)(u:SU N):
    (∑' p:ℕ,measuredTerm c j p u)=stateDensity j u*actualTest c j u:=by
  have E(p:ℕ):measuredTerm c j p u=stateDensity j u*((c*sqrt (((j:ℝ)⁻¹)*‖u‖^2))^(2*p)/((2*p).factorial:ℝ)):=by
    unfold measuredTerm stateDensity integrand polynomialTest
    simp only [one_mul,eval_mul,eval_pow,eval_C,eval_X]
    rw [mul_pow c,pow_mul (sqrt _),sq_sqrt (by positivity)]
    ring
  simp_rw [E]
  rw [tsum_mul_left,←Real.cosh_eq_tsum]
  rfl
/-- Entire physically measured normalized heavy-state radial test. -/
theorem actual_entire_series{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    (∫u:SU N,stateDensity j u*actualTest c j u)=∑'p:ℕ,term N2 c j p:=by
  have H:Summable (fun p:ℕ↦∫u:SU N,‖measuredTerm c j p u‖):=by
    simp_rw [Real.norm_of_nonneg (measure_term_nonneg N2 c j _ _),measure_term_actual N2 c j]
    apply (major_summable N c).of_nonneg_of_le
    · intro p
      rw [←measure_term_actual N2 c j p]
      exact integral_nonneg (measure_term_nonneg N2 c j p)
    · intro p
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using term_domination N2 c J p)
  simp_rw [←actual_point_series N2]
  rw [←integral_tsum_of_summable_integral_norm (measure_term_int N2 c j) H]
  simp_rw [measure_term_actual N2 c j]
theorem actual_entire_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (fun j:ℕ↦∫u:SU N,stateDensity j u*actualTest c j u) atTop
      (𝓝 (∑' p:ℕ, c^(2*p)*((2*p).choose p:ℝ)/((2*p).factorial:ℝ))):=by
  apply (genuine_series_limit N2 c).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  exact (actual_entire_series N2 c J).symm
#print axioms actual_entire_series
#print axioms actual_entire_limit
end AdS5CFT4.Localization.LargeChargeRadial
