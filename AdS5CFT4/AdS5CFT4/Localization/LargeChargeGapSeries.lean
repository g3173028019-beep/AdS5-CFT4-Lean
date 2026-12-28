import AdS5CFT4.Localization.LargeChargeGapDensity
import AdS5CFT4.Localization.LargeChargeRadialMajorant
/-! All-degree actual finite-rank gap cosine series of the heavy
radial state. The measured angular coefficients are never fit to
an assumed direction law. The radial finite-walk bound and pointwise
gap bound provide an entire summable majorant, uniform in j≥1. -/
noncomputable section
open Real Finset MvPolynomial Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein TTStarRadialMeasure TTStarLaguerreTower TTStarHankel

def arg{N:ℕ}(c:ℝ)(j:ℕ)(x:cartan N)(i k:Fin N):ℝ:=
  c*sqrt ((2*(j:ℝ))⁻¹)*(x i-x k)

def positiveMoment{N:ℕ}(c:ℝ)(j p:ℕ)(x:cartan N):ℝ:=
  density j x*∑i:Fin N,∑k:Fin N,(arg c j x i k)^(2*p)/((2*p).factorial:ℝ)

def term{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):ℝ:=
  angularMoment N p*LargeChargeRadial.term N2 c j p

theorem positive_nonneg{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ)(x:cartan N):0≤positiveMoment c j p x:=by
  unfold positiveMoment
  apply mul_nonneg (density_nonneg N2 _ _)
  exact sum_nonneg (fun _ _↦sum_nonneg (fun _ _↦div_nonneg (by rw [pow_mul];positivity) (by positivity)))

theorem arg_moment{N:ℕ}(c:ℝ)(j p:ℕ)(x:cartan N):
    (∑i:Fin N,∑k:Fin N,(arg c j x i k)^(2*p)/((2*p).factorial:ℝ))=
      c^(2*p)/((2*p).factorial:ℝ)*eval x (gapScaledPoly N j p):=by
  unfold gapScaledPoly
  rw [map_mul,eval_C,gap_eval]
  simp only [mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro k _
  unfold arg
  rw [mul_pow,mul_pow,pow_mul (sqrt _),sq_sqrt (by positivity)]
  ring

theorem positive_readout{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ)(x:cartan N):
    positiveMoment c j p x=
      (c^(2*p)/((2*p).factorial:ℝ))*(eval x (gapScaledPoly N j p*(tower N j*tower N j))/
        (partition N*towerNorm N j)):=by
  unfold positiveMoment density
  rw [arg_moment]
  simp only [map_mul]
  ring

theorem positive_integrable{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):
    Integrable (positiveMoment (N:=N) c j p) (weylMeasure N):=by
  have I:Integrable (fun x:cartan N↦
      (c^(2*p)/((2*p).factorial:ℝ))*(eval x (gapScaledPoly N j p*(tower N j*tower N j))/
        (partition N*towerNorm N j))) (weylMeasure N):=
      ((poly_integrable _).div_const _).const_mul _
  exact I.congr (Eventually.of_forall (fun x↦(positive_readout N2 c j p x).symm))

theorem positive_actual{N:ℕ}(N2:1<N)(c:ℝ)(j p:ℕ):
    (∫x:cartan N,positiveMoment c j p x ∂weylMeasure N)=term N2 c j p:=by
  simp_rw [positive_readout N2]
  rw [integral_const_mul,integral_div,←div_div,←measured,tower_gap_exact N2]
  unfold term LargeChargeRadial.term radialMoment LargeChargeRadial.actualMoment towerNorm
  ring

theorem term_dom{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j)(p:ℕ):
    ‖term N2 c j p‖≤(N:ℝ)^2*LargeChargeRadial.major N (2*c) p:=by
  have V:=angular_bounds N2 p
  have P:=LargeChargeRadial.actualMoment_bounds N2 J p
  have R:0≤LargeChargeRadial.term N2 c j p:=by unfold LargeChargeRadial.term;exact div_nonneg (mul_nonneg (by rw [pow_mul];positivity) P.1) (by positivity)
  have E:(4:ℝ)^p*LargeChargeRadial.term N2 c j p=LargeChargeRadial.term N2 (2*c) j p:=by
    unfold LargeChargeRadial.term
    rw [mul_pow,pow_mul (2:ℝ)]
    norm_num
    ring
  unfold term
  rw [Real.norm_of_nonneg (mul_nonneg V.1 R)]
  calc _≤((N:ℝ)^2*4^p)*LargeChargeRadial.term N2 c j p:=mul_le_mul_of_nonneg_right V.2 R
       _=(N:ℝ)^2*LargeChargeRadial.term N2 (2*c) j p:=by rw [mul_assoc,E]
       _≤_:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using LargeChargeRadial.term_domination N2 (2*c) J p)) (sq_nonneg _)

def limitTerm(N:ℕ)(c:ℝ)(p:ℕ):ℝ:=angularMoment N p*(c^(2*p)*((2*p).choose p:ℝ)/((2*p).factorial:ℝ))
theorem term_limit{N:ℕ}(N2:1<N)(c:ℝ)(p:ℕ):
    Tendsto (fun j:ℕ↦term N2 c j p) atTop (𝓝 (limitTerm N c p)):=
  (LargeChargeRadial.term_limit N2 c p).const_mul _

def signedMoment{N:ℕ}(c:ℝ)(j p:ℕ)(x:cartan N):ℝ:=(-1:ℝ)^p*positiveMoment c j p x
def cosineAverage(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=
  ∫x:cartan N,density j x*∑i:Fin N,∑k:Fin N,cos (arg c j x i k) ∂weylMeasure N

theorem signed_pointwise{N:ℕ}(c:ℝ)(j:ℕ)(x:cartan N):
    (∑'p:ℕ,signedMoment c j p x)=density j x*∑i:Fin N,∑k:Fin N,cos (arg c j x i k):=by
  have E(p:ℕ):signedMoment c j p x=
      density j x*(∑i:Fin N,∑k:Fin N,(-1:ℝ)^p*(arg c j x i k)^(2*p)/((2*p).factorial:ℝ)):=by
    unfold signedMoment positiveMoment
    rw [←mul_assoc,mul_comm ((-1:ℝ)^p) (density j x),mul_assoc]
    congr 1
    simp only [mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro k _
    ring
  simp_rw [E,tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun i _↦summable_sum (fun k _↦(Real.hasSum_cos (arg c j x i k)).summable))]
  apply congrArg (fun w:ℝ↦density j x*w)
  apply sum_congr rfl;intro i _
  rw [Summable.tsum_finsetSum (fun k _↦(Real.hasSum_cos (arg c j x i k)).summable)]
  simp_rw [←Real.cos_eq_tsum]

theorem cosine_series{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    cosineAverage N c j=∑'p:ℕ,(-1:ℝ)^p*term N2 c j p:=by
  have I(p:ℕ):Integrable (signedMoment (N:=N) c j p) (weylMeasure N):=(positive_integrable N2 c j p).const_mul _
  have D:Summable (fun p:ℕ↦∫x:cartan N,‖signedMoment c j p x‖ ∂weylMeasure N):=by
    have E(p:ℕ)(x:cartan N):‖signedMoment c j p x‖=positiveMoment c j p x:=by
      unfold signedMoment
      rw [norm_mul,norm_pow,Real.norm_of_nonneg (positive_nonneg N2 c j p x)]
      simp
    simp_rw [E,positive_actual N2]
    apply ((LargeChargeRadial.major_summable N (2*c)).mul_left ((N:ℝ)^2)).of_nonneg_of_le
    · intro p
      rw [←positive_actual N2]
      exact integral_nonneg (positive_nonneg N2 c j p)
    · intro p
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using term_dom N2 c J p)
  unfold cosineAverage
  simp_rw [←signed_pointwise]
  rw [←integral_tsum_of_summable_integral_norm I D]
  simp_rw [signedMoment,integral_const_mul,positive_actual N2]

def limitingCosine(N:ℕ)(c:ℝ):ℝ:=∑'p:ℕ,(-1:ℝ)^p*limitTerm N c p
theorem cosine_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (cosineAverage N c) atTop (𝓝 (limitingCosine N c)):=by
  have J:=tendsto_tsum_of_dominated_convergence ((LargeChargeRadial.major_summable N (2*c)).mul_left ((N:ℝ)^2))
    (fun p:ℕ↦(term_limit N2 c p).const_mul ((-1:ℝ)^p))
    (show ∀ᶠ j:ℕ in atTop,∀p:ℕ,‖(-1:ℝ)^p*term N2 c j p‖≤(N:ℝ)^2*LargeChargeRadial.major N (2*c) p by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with j J p
      simpa [norm_mul,norm_pow] using term_dom N2 c J p)
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  exact (cosine_series N2 c J).symm
#print axioms cosine_series
#print axioms cosine_limit
end AdS5CFT4.Localization.LargeChargeGap
