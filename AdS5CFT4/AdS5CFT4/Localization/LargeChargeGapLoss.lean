import AdS5CFT4.Localization.LargeChargeGapSeries
import AdS5CFT4.Localization.LargeChargeGapLowAngular
/-! True cosine deficit of the arbitrary-rank heavy Cartan model,
with uniform first-moment domination suitable for the original
Barnes half-line Laplace integral. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein TTStarRadialMeasure TTStarRadialPolynomial

instance weylFinite(N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem eval_meas{N:ℕ}(p:Poly N):Measurable (fun x:cartan N↦eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q P Q=>simpa only [map_add] using P.fun_add Q
  | mul_X p i P=>simpa only [map_mul,eval_X] using P.fun_mul (measurable_pi_apply i)

theorem density_meas{N:ℕ}(j:ℕ):Measurable (density (N:=N) j):=by
  unfold density
  exact ((eval_meas (tower N j)).pow_const 2).div_const _

def deficit{N:ℕ}(c:ℝ)(j:ℕ)(x:cartan N):ℝ:=∑i:Fin N,∑k:Fin N,(1-cos (arg c j x i k))
def loss(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=∫x:cartan N,density j x*deficit c j x ∂weylMeasure N

theorem deficit_nonneg{N:ℕ}(c:ℝ)(j:ℕ)(x:cartan N):0≤deficit c j x:=
  sum_nonneg (fun _ _↦sum_nonneg (fun _ _↦sub_nonneg.mpr (cos_le_one _)))

theorem loss_point{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ)(x:cartan N):
    0≤density j x*deficit c j x ∧ density j x*deficit c j x≤positiveMoment c j 1 x:=by
  refine ⟨mul_nonneg (density_nonneg N2 j x) (deficit_nonneg c j x),?_⟩
  unfold deficit positiveMoment
  apply mul_le_mul_of_nonneg_left _ (density_nonneg N2 j x)
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro k _
  norm_num
  linarith [Real.one_sub_sq_div_two_le_cos (x:=arg c j x i k)]

theorem deficit_joint_meas(N j:ℕ):Measurable (fun z:ℝ×cartan N↦density j z.2*deficit z.1 j z.2):=by
  apply Measurable.mul ((density_meas j).comp measurable_snd)
  unfold deficit
  apply Finset.measurable_sum;intro i _
  apply Finset.measurable_sum;intro k _
  unfold arg
  fun_prop

theorem loss_meas(N j:ℕ):Measurable (fun c:ℝ↦loss N c j):=by
  unfold loss
  exact (deficit_joint_meas N j).stronglyMeasurable.integral_prod_right'.measurable

theorem loss_integrable{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    Integrable (fun x:cartan N↦density j x*deficit c j x) (weylMeasure N):=by
  have M:Measurable (fun x:cartan N↦density j x*deficit c j x):=by
    apply Measurable.mul (density_meas j)
    unfold deficit
    apply Finset.measurable_sum;intro i _
    apply Finset.measurable_sum;intro k _
    unfold arg
    fun_prop
  have B:∀ᵐx:cartan N ∂weylMeasure N,‖density j x*deficit c j x‖≤positiveMoment c j 1 x:=by
    filter_upwards with x
    rw [Real.norm_of_nonneg (loss_point N2 c j x).1]
    exact (loss_point N2 c j x).2
  exact (positive_integrable N2 c j 1).mono' M.aestronglyMeasurable B

theorem loss_eq{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    loss N c j=(N:ℝ)^2-cosineAverage N c j:=by
  have E(x:cartan N):density j x*deficit c j x=
      (N:ℝ)^2*density j x-density j x*(∑i:Fin N,∑k:Fin N,cos (arg c j x i k)):=by
    unfold deficit
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have R:Integrable (fun x:cartan N↦density j x*∑i:Fin N,∑k:Fin N,cos (arg c j x i k)) (weylMeasure N):=by
    apply (((density_integrable (N:=N) j).const_mul ((N:ℝ)^2)).sub (loss_integrable N2 c j)).congr
    filter_upwards with x
    change (N:ℝ)^2*density j x-density j x*deficit c j x=_
    rw [E]
    ring
  unfold loss cosineAverage
  simp_rw [E]
  rw [integral_sub ((density_integrable j).const_mul _) R,integral_const_mul,density_mass N2,mul_one]

theorem first_radial{N:ℕ}(N2:1<N)(j:ℕ):
    LargeChargeRadial.actualMoment N2 j 1=(shape N+2*j)*(j:ℝ)⁻¹:=by
  unfold LargeChargeRadial.actualMoment
  simp only [pow_one,←mul_assoc]
  rw [mul_assoc,MassLocal.radial_read_C,MassLocal.radial_state_mean N2]
  have H:(TTStarHankel.h (shape N) j)≠0:=(tower_positive N2 j).ne'
  field_simp [H]

theorem first_term{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    term N2 c j 1=(N:ℝ)*c^2*((shape N+2*j)*(j:ℝ)⁻¹):=by
  unfold term LargeChargeRadial.term
  rw [angular_one N2,first_radial N2]
  norm_num
  ring

theorem loss_bound{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    0≤loss N c j ∧ loss N c j≤(N:ℝ)*(shape N+2)*c^2:=by
  have H:0≤(j:ℝ)⁻¹:=by positivity
  have F:(j:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast J)
  have N':0 ≤ shape N:=(shape_positive N2).le
  have J':(j:ℝ)≠0:=by exact_mod_cast J.ne'
  have X:(shape N+2*j)*(j:ℝ)⁻¹ ≤ shape N+2:=by
    rw [add_mul,mul_assoc,mul_inv_cancel₀ J',mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left F N']
  refine ⟨integral_nonneg (fun x↦(loss_point N2 c j x).1),?_⟩
  calc loss N c j≤∫x:cartan N,positiveMoment c j 1 x ∂weylMeasure N:=
        integral_mono (loss_integrable N2 c j) (positive_integrable N2 c j 1) (fun x↦(loss_point N2 c j x).2)
       _=term N2 c j 1:=positive_actual N2 c j 1
       _≤_:=by rw [first_term N2];nlinarith only [mul_le_mul_of_nonneg_left X (show 0≤(N:ℝ)*c^2 by positivity)]

def limitingLoss(N:ℕ)(c:ℝ):ℝ:=(N:ℝ)^2-limitingCosine N c

theorem loss_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (loss N c) atTop (𝓝 (limitingLoss N c)):=by
  have H:=(cosine_limit N2 c).const_sub ((N:ℝ)^2)
  exact H.congr (fun j↦(loss_eq N2 c j).symm)
#print axioms loss_bound
#print axioms loss_limit
end AdS5CFT4.Localization.LargeChargeGap
