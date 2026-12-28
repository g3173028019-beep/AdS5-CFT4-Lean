import AdS5CFT4.Localization.LargeChargeWilsonDictionary
/-! The same true normalized heavy-state measure has a controlled
signed characteristic cosine readout. The absolute Taylor majorant
has already been proved for the entire positive readout; no analytic
continuation of a formal asymptotic expansion is needed. -/
noncomputable section
open Real MeasureTheory Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel MassLocal JanusGaugeFrame

def signTerm{N:ℕ}(c:ℝ)(j p:ℕ)(u:SU N):ℝ:=(-1:ℝ)^p*measuredTerm c j p u
def charTest{N:ℕ}(c:ℝ)(j:ℕ)(u:SU N):ℝ:=cos (c*sqrt (((j:ℝ)⁻¹)*‖u‖^2))
def charMoment{N:ℕ}(c:ℝ)(j:ℕ):ℝ:=∫u:SU N,stateDensity j u*charTest c j u
def besselJ(c:ℝ):ℝ:=∑'p:ℕ,(-1:ℝ)^p*Annular.besselTerm c 0 p
lemma signed_norm{N:ℕ}(c:ℝ)(j p:ℕ)(u:SU N):
    ‖signTerm c j p u‖=‖measuredTerm c j p u‖:=by
  unfold signTerm;rw [norm_mul,norm_pow];simp
lemma signed_int{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):Integrable (signTerm (N:=N) c j p):=
  (measure_term_int N2 c j p).const_mul _
lemma signed_actual{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):
    (∫u:SU N,signTerm c j p u)=(-1:ℝ)^p*term N2 c j p:=by
  simp_rw [signTerm];rw [integral_const_mul,measure_term_actual N2]
lemma signed_point{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ)(u:SU N):
    (∑'p:ℕ,signTerm c j p u)=stateDensity j u*charTest c j u:=by
  have E(p:ℕ):signTerm c j p u=stateDensity j u*((-1:ℝ)^p*(c*sqrt (((j:ℝ)⁻¹)*‖u‖^2))^(2*p)/((2*p).factorial:ℝ)):=by
    unfold signTerm measuredTerm stateDensity integrand polynomialTest
    simp only [one_mul,eval_mul,eval_pow,eval_C,eval_X]
    rw [mul_pow c,pow_mul (sqrt _),sq_sqrt (by positivity)]
    ring
  simp_rw [E,tsum_mul_left,←Real.cos_eq_tsum]
  rfl
theorem char_series{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    charMoment (N:=N) c j=∑'p:ℕ,(-1:ℝ)^p*term N2 c j p:=by
  have H:Summable (fun p:ℕ↦∫u:SU N,‖signTerm c j p u‖):=by
    simp_rw [signed_norm,Real.norm_of_nonneg (measure_term_nonneg N2 c j _ _),measure_term_actual N2 c j]
    apply (major_summable N c).of_nonneg_of_le
    · intro p
      rw [←measure_term_actual N2 c j p]
      exact integral_nonneg (measure_term_nonneg N2 c j p)
    · intro p
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using term_domination N2 c J p)
  simp_rw [charMoment,←signed_point N2]
  rw [←integral_tsum_of_summable_integral_norm (signed_int N2 c j) H]
  simp_rw [signed_actual N2 c j]
theorem char_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (charMoment (N:=N) c) atTop (𝓝 (besselJ c)):=by
  have H:=tendsto_tsum_of_dominated_convergence (major_summable N c)
    (fun p:ℕ↦(term_limit N2 c p).const_mul ((-1:ℝ)^p))
    (show ∀ᶠ j:ℕ in atTop,∀p:ℕ,‖(-1:ℝ)^p*term N2 c j p‖ ≤ major N c p by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with j J p
      simpa [norm_mul,norm_pow] using term_domination N2 c J p)
  simp_rw [limit_term] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  exact (char_series N2 c J).symm
#print axioms char_series
#print axioms char_limit
end AdS5CFT4.Localization.LargeChargeRadial
