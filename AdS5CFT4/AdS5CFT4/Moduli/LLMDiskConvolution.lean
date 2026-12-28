import AdS5CFT4.Moduli.LLMAngularIntegral
import AdS5CFT4.Moduli.LLMDiskPrimitive
import AdS5CFT4.Moduli.LLMDiskPolar
import AdS5CFT4.Moduli.LLMOneForm
import AdS5CFT4.Moduli.LLMDiskMap

/-! Both LLM disk fields are *evaluations* of the full, independent
Cartesian scalar and connection-area integrals. In consequence the
circular black boundary function produces the global vacuum metric,
not merely an ansatz with the correct edge jump. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Set Filter Metric MeasureTheory Real
open scoped Topology
def polarConnection(R r y:ℝ):ℝ:=∫w in ball (0:ℂ) R,r*VY (r-w.re) (-w.im) y
theorem source_den(s r y θ:ℝ):
    den (r-(polarPoint s θ).re) (-(polarPoint s θ).im) y=denAngle (A s r y) (2*r*s) θ:=by
  unfold polarPoint den denAngle A;simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring_nf
  linear_combination (norm:=ring_nf) s^2*(Real.sin_sq_add_cos_sq θ)
theorem source_row {s r y:ℝ}(hs:0≤s)(hr:0≤r)(hy:0<y):
    s*(∫θ in 0..2*π,K y ((r:ℂ)-polarPoint s θ))=shellZ s r y ∧
    s*(∫θ in 0..2*π,r*VY (r-(polarPoint s θ).re) (-(polarPoint s θ).im) y)=shellV s r y :=by
  have pp:0≤2*r*s:=by positivity
  have lt:2*r*s<A s r y:=by unfold A;nlinarith [sq_nonneg (s-r),sq_pos_of_pos hy]
  obtain ⟨dp,sq⟩:=discriminant hy s r
  have eqd:(disc s r y)^2=(A s r y)^2-(2*r*s)^2:=by rw [sq];unfold A B;ring
  obtain ⟨iz,ic⟩:=squared_angular pp lt dp eqd
  let F:=fun θ↦1/(denAngle (A s r y) (2*r*s) θ)^2
  let G:=fun θ↦cos θ/(denAngle (A s r y) (2*r*s) θ)^2
  have f:Continuous F:=by unfold F denAngle;fun_prop (disch:=exact fun θ↦pow_ne_zero _ (angle_positive pp lt θ).ne')
  have g:Continuous G:=by unfold G denAngle;fun_prop (disch:=exact fun θ↦pow_ne_zero _ (angle_positive pp lt θ).ne')
  have kz(θ:ℝ):K y ((r:ℂ)-polarPoint s θ)=(y^2/π)*F θ:=by
    rw [K_components,green];simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
    rw [source_den];unfold F;ring
  have kv(θ:ℝ):r*VY (r-(polarPoint s θ).re) (-(polarPoint s θ).im) y=(r^2/π)*F θ-(r*s/π)*G θ:=by
    rw [VY,source_den];unfold polarPoint G F
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]
    ring
  change (∫θ in 0..2*π,F θ)=_ at iz
  change (∫θ in 0..2*π,G θ)=_ at ic
  constructor
  · simp_rw [kz];rw [intervalIntegral.integral_const_mul,iz];unfold shellZ;field_simp <;>ring
  · simp_rw [kv];rw [intervalIntegral.integral_sub ((f.const_mul _).intervalIntegrable _ _) ((g.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,iz,ic]
    unfold shellV A B;field_simp;ring

theorem disk_convolution {R r y:ℝ}(hR:0≤R)(hr:0≤r)(hy:0<y):
    zfield (ball (0:ℂ) R) (r:ℂ) y=diskZ R r y ∧ polarConnection R r y=diskV R r y:=by
  have ck:Continuous (fun w:ℂ↦K y ((r:ℂ)-w)):=by
    unfold K rad;fun_prop (disch:=exact fun w↦mul_ne_zero pi_ne_zero (pow_ne_zero _ (by positivity:‖(r:ℂ)-w‖^2+y^2≠0)))
  have cv:Continuous (fun w:ℂ↦r*VY (r-w.re) (-w.im) y):=by
    unfold VY den;fun_prop (disch:=exact fun w↦mul_ne_zero pi_ne_zero (pow_ne_zero _ (by positivity:(r-w.re)^2+(-w.im)^2+y^2≠0)))
  obtain ⟨z,v⟩:=radial_disk hy R r
  have c1:(∫s in 0..R,s*(∫θ in 0..2*π,K y ((r:ℂ)-polarPoint s θ)))=∫s in 0..R,shellZ s r y:=by
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le hR] at hs;exact (source_row hs.1 hr hy).1
  have c2:(∫s in 0..R,s*(∫θ in 0..2*π,r*VY (r-(polarPoint s θ).re) (-(polarPoint s θ).im) y))=∫s in 0..R,shellV s r y:=by
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le hR] at hs;exact (source_row hs.1 hr hy).2
  rw [zfield,filling_original measurableSet_ball,polar_disk _ ck hR,c1,z,polarConnection,polar_disk _ cv hR,c2,v];constructor <;>ring
#print axioms disk_convolution
end AdS5CFT4.Moduli.LLM
