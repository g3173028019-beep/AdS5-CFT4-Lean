import AdS5CFT4.Moduli.RGDiskGreen
import AdS5CFT4.Moduli.RGDiskMeasure
import AdS5CFT4.Moduli.ShapePlaneAngular
/-! The normalized continuous disk harmonic function equals the
original Cartesian two-dimensional charge-smearing integral.
Measure and charge moments are separate from the metric result.
This is a continuum D3 distribution, not an exact finite-N stack. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set MeasureTheory
open AdS5CFT4.Moduli.Shape (proj2 angular_pair)
open scoped Interval
def cartKernel(u w:ℝ)(z:ℝ×ℝ):ℝ:=((z.1-u)^2+z.2^2+w^2)⁻¹^2
def cartGreen(a u w:ℝ):ℝ:=(1/(π*a^2))*∫z in disk a,cartKernel u w z
theorem actual_cartGreen {a w:ℝ}(ap:0<a)(wp:0<w)(u:ℝ):
    cartGreen a u w=diskGreen a u w:=by
  have d:Continuous (fun z:ℝ×ℝ=>(z.1-u)^2+z.2^2+w^2):=by fun_prop
  have C:Continuous (cartKernel u w):=(d.inv₀ (fun z=>ne_of_gt (by positivity [wp]))).pow 2
  unfold cartGreen diskGreen
  rw [true_disk_polar ap _ C]
  congr 1;apply intervalIntegral.integral_congr;intro r _
  apply intervalIntegral.integral_congr;intro t _
  unfold cartKernel raw ray
  change r*((r*cos t-u)^2+(r*sin t)^2+w^2)⁻¹^2=r/D u w r t^2
  have e:(r*cos t-u)^2+(r*sin t)^2+w^2=D u w r t:=by
    unfold D;linear_combination r^2*cos_sq_add_sin_sq t
  rw [e];simp [inv_pow,div_eq_mul_inv] <;>ring
def moment2(a b c:ℝ):ℝ:=(1/(π*a^2))*∫z in disk a,(b*z.1+c*z.2)^2
def moment4(a b c:ℝ):ℝ:=(1/(π*a^2))*∫z in disk a,(b*z.1+c*z.2)^4
theorem actual_moment2 {a:ℝ}(ap:0<a)(b c:ℝ):moment2 a b c=a^2/4*(b^2+c^2):=by
  have Cf:Continuous (fun z:ℝ×ℝ=>(b*z.1+c*z.2)^2):=by fun_prop
  unfold moment2;rw [true_disk_polar ap _ Cf]
  have e(r t:ℝ):r*(b*(ray r t).1+c*(ray r t).2)^2=r^3*proj2 b c t^2:=by unfold ray proj2;ring
  have q:(∫t in -π..π,proj2 b c t^2)=π*(b^2+c^2):=by
    rw [intervalIntegral.integral_of_le (show -π≤π by linarith [pi_pos]),integral_Ioc_eq_integral_Ioo];exact (angular_pair b c).1
  simp_rw [e,intervalIntegral.integral_const_mul,q,intervalIntegral.integral_mul_const]
  rw [integral_pow];norm_num;field_simp [ap.ne',pi_ne_zero] <;>ring
theorem actual_moment4 {a:ℝ}(ap:0<a)(b c:ℝ):moment4 a b c=a^4/8*(b^2+c^2)^2:=by
  have Cf:Continuous (fun z:ℝ×ℝ=>(b*z.1+c*z.2)^4):=by fun_prop
  unfold moment4;rw [true_disk_polar ap _ Cf]
  have e(r t:ℝ):r*(b*(ray r t).1+c*(ray r t).2)^4=r^5*proj2 b c t^4:=by unfold ray proj2;ring
  have q:(∫t in -π..π,proj2 b c t^4)=(3/4)*π*(b^2+c^2)^2:=by
    rw [intervalIntegral.integral_of_le (show -π≤π by linarith [pi_pos]),integral_Ioc_eq_integral_Ioo];exact (angular_pair b c).2
  simp_rw [e,intervalIntegral.integral_const_mul,q,intervalIntegral.integral_mul_const]
  rw [integral_pow];norm_num;field_simp [ap.ne',pi_ne_zero] <;>ring
#print axioms actual_cartGreen
#print axioms actual_moment2
#print axioms actual_moment4
end AdS5CFT4.Moduli.RGWall.Disk
