import AdS5CFT4.Localization.MixedF1Param
/-! Complete actual Feynman-parameter integral including the square
root endpoint singularity. Its L1 bound is u^(-1/2)/r³; the upper
endpoint is regular for any nonzero transverse radius. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def width(r a u:ℝ):ℝ:=r^2+(1-u)*a^2
def outer(r a u:ℝ):ℝ:=u/(mass r a u*sqrt (mass r a u))
def outerPrimitive(r a u:ℝ):ℝ:=2*sqrt u/((r^2+a^2)*sqrt (width r a u))
theorem width_pos{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(H:u≤1):0<width r a u:=by
  unfold width;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos R) (mul_nonneg (sub_nonneg.mpr H) (sq_nonneg a))
theorem outer_normal{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(U:u∈Ioo 0 1):
    outer r a u=1/(sqrt u*(width r a u)*sqrt (width r a u)):=by
  have W:=width_pos R a U.2.le
  unfold outer
  change u/(u*width r a u*sqrt (u*width r a u))=_
  rw [sqrt_mul U.1.le]
  field_simp [U.1.ne',(sqrt_pos.mpr U.1).ne',W.ne',(sqrt_pos.mpr W).ne']
theorem outer_D{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(U:u∈Ioo 0 1):
    HasDerivAt (outerPrimitive r a) (outer r a u) u:=by
  have W:=width_pos R a U.2.le
  have A:0<r^2+a^2:=by positivity
  have J:HasDerivAt (width r a) (-a^2) u:=by
    unfold width
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul_const (a^2)).const_add (r^2) using 1
    <;>ring
  have B:=((hasDerivAt_id' u).sqrt U.1.ne').const_mul 2
  have D:=((J.sqrt W.ne').const_mul (r^2+a^2))
  convert B.div D (mul_ne_zero A.ne' (sqrt_pos.mpr W).ne') using 1
  · rfl
  · rw [outer_normal R a U]
    field_simp [(sqrt_pos.mpr U.1).ne',(sqrt_pos.mpr W).ne',A.ne',W.ne']
    rw [sq_sqrt U.1.le,sq_sqrt W.le]
    unfold width
    ring

theorem outer_i{r:ℝ}(R:0<r)(a:ℝ):IntegrableOn (outer r a) (Ioo 0 1):=by
  have G:IntegrableOn (fun u:ℝ↦u^(-1/2:ℝ)) (Ioo 0 1):=(intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1 by norm_num)).mpr (by norm_num)
  apply ((G.const_mul (r^3)⁻¹)).mono'
  · exact (show Measurable (outer r a) by unfold outer mass;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    have W:=width_pos R a U.2.le
    rw [Real.norm_eq_abs]
    unfold outer
    rw [abs_of_nonneg (div_nonneg U.1.le (mul_nonneg (mass_pos R a U).le (sqrt_nonneg _)))]
    change outer r a u ≤ _
    rw [outer_normal R a U]
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg U.1.le,←Real.sqrt_eq_rpow]
    have E:r^2≤width r a u:=by unfold width;nlinarith [mul_nonneg (sub_nonneg.mpr U.2.le) (sq_nonneg a)]
    have F:r≤ sqrt (width r a u):= (show sqrt (r^2)≤ sqrt (width r a u) from sqrt_le_sqrt E).trans' (by rw [sqrt_sq R.le])
    have L:0<sqrt u*r^3:=mul_pos (sqrt_pos.mpr U.1) (pow_pos R _)
    have M:sqrt u*r^3≤ sqrt u*width r a u*sqrt (width r a u):=by
      rw [show sqrt u*r^3=(sqrt u*r^2)*r by ring]
      gcongr
    have Q:=one_div_le_one_div_of_le L M
    convert Q using 1
    rw [one_div,mul_inv];ring

theorem outer_end0{r:ℝ}(R:0<r)(a:ℝ):ContinuousAt (outerPrimitive r a) 0:=by
  have A:Continuous (width r a):=by unfold width;fun_prop
  exact (continuous_const.mul continuous_sqrt).continuousAt.div (continuous_const.mul (continuous_sqrt.comp A)).continuousAt
    (mul_ne_zero (by positivity) (sqrt_pos.mpr (width_pos R a (by norm_num))).ne')
theorem outer_end1{r:ℝ}(R:0<r)(a:ℝ):ContinuousAt (outerPrimitive r a) 1:=by
  have A:Continuous (width r a):=by unfold width;fun_prop
  exact (continuous_const.mul continuous_sqrt).continuousAt.div (continuous_const.mul (continuous_sqrt.comp A)).continuousAt
    (mul_ne_zero (by positivity) (sqrt_pos.mpr (width_pos R a le_rfl)).ne')
theorem outer_actual{r:ℝ}(R:0<r)(a:ℝ):
    (∫u:ℝ in Ioo 0 1,outer r a u)=2/(r*(r^2+a^2)):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have E:IntervalIntegrable (outer r a) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact outer_i R a
  have B:= (outer_end0 R a).continuousWithinAt (s:=Ioi 0)
  have T:= (outer_end1 R a).continuousWithinAt (s:=Iio 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (fun u U↦outer_D R a U) E B T]
  unfold outerPrimitive width
  norm_num
  rw [sqrt_sq R.le];ring

#print axioms outer_D
#print axioms outer_actual
end AdS5CFT4.Localization.MixedF1
