import AdS5CFT4.Moduli.RGDiskMeasure
/-! Actual Cartesian two-disk moments from the already checked
Lebesgue polar change of variable. Radius a is the physical D3
disk radius in the six-dimensional transverse harmonic solution,
not an LLM phase-space radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskInertia
open Real Set MeasureTheory
open AdS5CFT4.Moduli.RGWall.Disk (disk ray true_disk_polar disk_area)
open scoped Interval
def mean(a:ℝ)(f:ℝ×ℝ→ℝ):ℝ:=(∫z in disk a,f z)/(π*a^2)
theorem actual_angular_squares:
    (∫t in -π..π,Real.cos t^2)=π ∧(∫t in -π..π,Real.sin t^2)=π:=by
  rw [integral_cos_sq,integral_sin_sq]
  simp <;>ring
theorem actual_angular_mixed:(∫t in -π..π,Real.cos t*Real.sin t)=0:=by
  have E:∀t∈uIcc (-π) π,HasDerivAt (fun t=>Real.sin t^2/2) (Real.cos t*Real.sin t) t:=by
    intro t _
    apply (((Real.hasDerivAt_sin t).pow 2).div_const 2).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt E ((continuous_cos.mul continuous_sin).intervalIntegrable _ _)]
  simp
theorem actual_disk_squares {a:ℝ}(ha:0<a):
    (∫z in disk a,z.1^2)=π*a^4/4∧(∫z in disk a,z.2^2)=π*a^4/4:=by
  rw [true_disk_polar ha _ (by fun_prop:Continuous (fun z:ℝ×ℝ=>z.1^2)),
      true_disk_polar ha _ (by fun_prop:Continuous (fun z:ℝ×ℝ=>z.2^2))]
  have X(r:ℝ):(∫ t in -π..π,r*(ray r t).1^2)=π*r^3:=by
    have E:(fun t=>r*(ray r t).1^2)=(fun t=>r^3*Real.cos t^2):=by funext t;unfold ray;ring
    rw [E,intervalIntegral.integral_const_mul,actual_angular_squares.1];ring
  have Y(r:ℝ):(∫ t in -π..π,r*(ray r t).2^2)=π*r^3:=by
    have E:(fun t=>r*(ray r t).2^2)=(fun t=>r^3*Real.sin t^2):=by funext t;unfold ray;ring
    rw [E,intervalIntegral.integral_const_mul,actual_angular_squares.2];ring
  constructor
  · simp_rw [X];rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
  · simp_rw [Y];rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
theorem actual_disk_mixed {a:ℝ}(ha:0<a):
    (∫z in disk a,z.1*z.2)=0:=by
  rw [true_disk_polar ha _ (by fun_prop)]
  have E(r:ℝ):(∫t in -π..π,r*((ray r t).1*(ray r t).2))=0:=by
    have F:(fun t=>r*((ray r t).1*(ray r t).2))=(fun t=>r^3*(Real.cos t*Real.sin t)):=by funext t;unfold ray;ring
    rw [F,intervalIntegral.integral_const_mul,actual_angular_mixed,mul_zero]
  simp_rw [E]
  simp
theorem actual_mean_second {a:ℝ}(ha:0<a):
    mean a (fun z=>z.1^2)=a^2/4∧mean a (fun z=>z.2^2)=a^2/4∧
    mean a (fun z=>z.1*z.2)=0:=by
  unfold mean
  rw [(actual_disk_squares ha).1,(actual_disk_squares ha).2,actual_disk_mixed ha]
  refine ⟨?_,?_,by simp⟩ <;>field_simp [Real.pi_ne_zero,ha.ne'] <;>ring
#print axioms actual_disk_squares
#print axioms actual_disk_mixed
#print axioms actual_mean_second
end AdS5CFT4.Gauge.CoulombDiskInertia
