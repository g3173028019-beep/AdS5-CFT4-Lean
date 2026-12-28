import AdS5CFT4.Perturbative.GKPScalarFiniteGReadout

/-! At every finite real coupling the actual nontruncated BES solution
is locally uniformly bounded over its entire real argument. This gives
true coupling continuity of the selected GKP hole momentum and energy
difference (not an assumed all-loop interpolation). -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def vacuumLocalCap(g:ℝ):ℝ:=localCap g+4*(|g|+1)^2*localCap g*massHalf*(‖physicalH g‖+1)

theorem vacuumLocalCap_nonneg(g:ℝ):0≤vacuumLocalCap g:=by
  unfold vacuumLocalCap
  positivity [localCap_nonneg g,massHalf_nonneg]

theorem actual_vacuum_locally_bounded(g:ℝ):
    ∀ᶠ a in 𝓝 g, ∀t:ℝ,|physicalQuotient a t|≤vacuumLocalCap g:=by
  have U:∀ᶠ a in 𝓝 g,|a| < |g|+1:=continuous_abs.continuousAt.tendsto (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have V:∀ᶠ a in 𝓝 g,‖physicalH a‖<‖physicalH g‖+1:=
    ((actual_H_cont g).norm) (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  filter_upwards [U,V,localCap_eventually g] with a A B C t
  have K:0≤localCap g:=localCap_nonneg g
  have H:=Happly_bound (fullKernel a) (physicalH a) t
  have T:=mul_le_mul_of_nonneg_left B.le (mul_nonneg K massHalf_nonneg)
  have L:|Happly (fullKernel a) (physicalH a) t|≤localCap g*massHalf*(‖physicalH g‖+1):=
    H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C massHalf_nonneg) (norm_nonneg _)).trans T)
  have P:a^2≤(|g|+1)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) A.le _
  rw [quotient_actual]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity:0≤4*a^2)]
  exact (add_le_add ((Kfull_bound a t 0).trans C)
    (mul_le_mul (mul_le_mul_of_nonneg_left P (by norm_num)) L (abs_nonneg _) (by positivity [massHalf_nonneg]))).trans_eq
      (by unfold vacuumLocalCap;ring)

theorem actual_GKP_momentum_integral_cont(g u:ℝ):
    Tendsto (fun a=>∫t in Ioi (0:ℝ),holePcorrection a u t) (𝓝 g)
      (𝓝 (∫t in Ioi (0:ℝ),holePcorrection g u t)):=by
  let C:=vacuumLocalCap g
  have C0:0≤C:=vacuumLocalCap_nonneg g
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>C* |u| * holeWeight t)
  · exact Eventually.of_forall (fun a=>(holeP_L1 a u).aestronglyMeasurable)
  · filter_upwards [actual_vacuum_locally_bounded g] with a A
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holePcorrection
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (A t) (holeWeight_nonneg T)) (sin_rapidity_bound u T)
      (abs_nonneg _) (mul_nonneg C0 (holeWeight_nonneg T))).trans_eq (by ring)
  · exact holeWeight_L1.const_mul _
  · apply ae_of_all _
    intro t
    unfold holePcorrection
    exact ((actual_quotient_cont g t).mul_const (holeWeight t)).mul_const (sin (u*t)/t)

theorem actual_GKP_relative_integral_cont(g u:ℝ):
    Tendsto (fun a=>∫t in Ioi (0:ℝ),holeErelative a u t) (𝓝 g)
      (𝓝 (∫t in Ioi (0:ℝ),holeErelative g u t)):=by
  let C:=vacuumLocalCap g
  have C0:0≤C:=vacuumLocalCap_nonneg g
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>C* |u| * holeWeight t)
  · exact Eventually.of_forall (fun a=>(holeErelative_L1 a u).aestronglyMeasurable)
  · filter_upwards [actual_vacuum_locally_bounded g] with a A
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holeErelative
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (A (-t)) (holeWeight_nonneg T)) (cos_rapidity_bound u T)
      (abs_nonneg _) (mul_nonneg C0 (holeWeight_nonneg T))).trans_eq (by ring)
  · exact holeWeight_L1.const_mul _
  · apply ae_of_all _
    intro t
    unfold holeErelative
    exact ((actual_quotient_cont g (-t)).mul_const (holeWeight t)).mul_const ((1-cos (u*t))/t)

theorem actual_GKP_momentum_coupling_cont(u:ℝ):Continuous (fun g=>holeMomentum g u):=by
  apply continuous_iff_continuousAt.mpr
  intro g
  unfold ContinuousAt holeMomentum
  exact tendsto_const_nhds.sub ((show Continuous (fun a:ℝ=>8*a^2) by fun_prop).continuousAt.tendsto.mul (actual_GKP_momentum_integral_cont g u))

theorem actual_GKP_relative_coupling_cont(u:ℝ):Continuous (fun g=>holeEnergyDifference g u):=by
  apply continuous_iff_continuousAt.mpr
  intro g
  unfold ContinuousAt holeEnergyDifference
  exact (show Continuous (fun a:ℝ=>8*a^2) by fun_prop).continuousAt.tendsto.mul (actual_GKP_relative_integral_cont g u)

#print axioms actual_GKP_momentum_coupling_cont
#print axioms actual_GKP_relative_coupling_cont
end AdS5CFT4.Perturbative.BES.Cusp
