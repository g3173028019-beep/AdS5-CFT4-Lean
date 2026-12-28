import AdS5CFT4.Gauge.KKNonAbelianGeometry
import AdS5CFT4.Moduli.D3ShellPolarBase
/-! Actual round S5 bilinear Cartesian covariance using the prior
independently proved ordinary spherical directional rotation law,
not an assumed isotropic expectation. The unit-coordinate sum
of squares fixes all angular second moments by actual integration;
polarization gives arbitrary real six-dimensional KK generators. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli
open AdS5CFT4.Moduli.Multi.Shell (sphere_direction_rotation)
open Real MeasureTheory Set
open scoped BigOperators ENNReal
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
  (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def axis(i:I):D3Transverse:=EuclideanSpace.single i 1
theorem axis_norm(i:I):‖axis i‖=1:=by simp [axis]
theorem axis_inner(i:I)(v:D3Transverse):inner ℝ (axis i) v=v i:=by
  simp [axis,EuclideanSpace.inner_single_left]

def sqObs(u:D3Transverse)(ω:FiveSphere):ℝ:=(inner ℝ u ω.val)^2
def sqMean(u:D3Transverse):ℝ:=∫ω:FiveSphere,sqObs u ω ∂sphereMeasure
theorem sqObs_cont(u:D3Transverse):Continuous (sqObs u):=by unfold sqObs;fun_prop
theorem sqObs_integrable(u:D3Transverse):Integrable (sqObs u) sphereMeasure:=by
  apply (integrable_const (‖u‖^2)).mono' (sqObs_cont u).aestronglyMeasurable
  filter_upwards with ω
  have H:=abs_real_inner_le_norm u ω.val
  rw [norm_eq_of_mem_sphere ω,mul_one] at H
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  unfold sqObs
  calc (inner ℝ u ω.val)^2=|inner ℝ u ω.val|^2:=(sq_abs _).symm
       _≤‖u‖^2:=pow_le_pow_left₀ (abs_nonneg _) H 2

theorem squared_rotation(u:D3Transverse)(un:‖u‖=1):sqMean u=sqMean (axis 0):=by
  have M:Measurable (fun x:ℝ=>ENNReal.ofReal (x^2)):=((continuous_id.pow 2).measurable).ennreal_ofReal
  have J:=sphere_direction_rotation u un _ M
  unfold sqMean sqObs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω:FiveSphere=>sq_nonneg (inner ℝ u ω.val))) (sqObs_cont u).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω:FiveSphere=>sq_nonneg (inner ℝ (axis 0) ω.val))) (sqObs_cont (axis 0)).aestronglyMeasurable]
  simp_rw [axis_inner]
  rw [J]

theorem axis_sq_mean_area:sqMean (axis 0)=π^3/6:=by
  have S:(∑i:I,sqMean (axis i))=6*sqMean (axis 0):=by
    simp_rw [squared_rotation (axis _) (axis_norm _)]
    simp [I]
  have E:(fun ω:FiveSphere=>∑i:I,sqObs (axis i) ω)=fun _=>1:=by
    funext ω
    unfold sqObs
    simp_rw [axis_inner]
    rw [←EuclideanSpace.real_norm_sq_eq]
    rw [norm_eq_of_mem_sphere ω]
    norm_num
  have U:(∑i:I,sqMean (axis i))=π^3:=by
    unfold sqMean
    rw [←integral_finsetSum Finset.univ (fun i _=>sqObs_integrable (axis i)),E,integral_const,smul_eq_mul,fiveSphere_area]
    ring
  linarith

theorem actual_direction_sq_mean(u:D3Transverse):sqMean u=π^3/6*‖u‖^2:=by
  by_cases hu:u=0
  · subst u;simp [sqMean,sqObs]
  · have hp:0<‖u‖:=norm_pos_iff.mpr hu
    let w:D3Transverse:=‖u‖⁻¹ • u
    have wn:‖w‖=1:=by
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    have Q:=squared_rotation w wn
    rw [axis_sq_mean_area] at Q
    have eq:u=‖u‖ • w:=by unfold w;rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    have E:sqMean u=‖u‖^2*sqMean w:=by
      conv_lhs => rw [eq]
      unfold sqMean
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      unfold sqObs
      rw [real_inner_smul_left,mul_pow]
    rw [E,Q]
    ring

def biObs(u v:D3Transverse)(ω:FiveSphere):ℝ:=inner ℝ u ω.val*inner ℝ v ω.val
theorem biObs_integrable(u v:D3Transverse):Integrable (biObs u v) sphereMeasure:=by
  have E:biObs u v=fun ω=>(sqObs (u+v) ω-sqObs u ω-sqObs v ω)/2:=by
    funext ω
    unfold biObs sqObs
    rw [inner_add_left]
    ring
  rw [E]
  exact (((sqObs_integrable (u+v)).sub (sqObs_integrable u)).sub (sqObs_integrable v)).div_const 2

theorem actual_bilinear_sphere(u v:D3Transverse):
    (∫ω:FiveSphere,biObs u v ω ∂sphereMeasure)=π^3/6*inner ℝ u v:=by
  have E:(fun ω:FiveSphere=>sqObs (u+v) ω)=
      (fun ω=>sqObs u ω+sqObs v ω+2*biObs u v ω):=by
    funext ω
    unfold sqObs biObs
    rw [inner_add_left]
    ring
  have H:sqMean (u+v)=sqMean u+sqMean v+2*(∫ω:FiveSphere,biObs u v ω ∂sphereMeasure):=by
    unfold sqMean
    rw [E]
    change (∫ω:FiveSphere,(sqObs u+sqObs v) ω + (fun ω=>2*biObs u v ω) ω ∂sphereMeasure)=_
    rw [integral_add ((sqObs_integrable u).add (sqObs_integrable v)) ((biObs_integrable u v).const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (sqObs_integrable u) (sqObs_integrable v),integral_const_mul]
  rw [actual_direction_sq_mean,actual_direction_sq_mean,actual_direction_sq_mean,norm_add_sq_real] at H
  linarith
#print axioms squared_rotation
#print axioms actual_direction_sq_mean
#print axioms actual_bilinear_sphere
end AdS5CFT4.Gauge.KKNonAbelian
