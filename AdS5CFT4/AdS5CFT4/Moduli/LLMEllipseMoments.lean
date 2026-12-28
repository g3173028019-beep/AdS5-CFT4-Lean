import AdS5CFT4.Moduli.LLMEllipseMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual second moments and area of a nonradial black ellipse.
The phase-space convention is dimensionless cell area 2π, i.e.
the circular filled N-state comparison disk has R²=2N. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ellipse
open Real Set MeasureTheory Metric
open scoped Interval

theorem polar_re(r θ:ℝ):(polarPoint r θ).re=r*cos θ:=by
  unfold polarPoint
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
theorem polar_im(r θ:ℝ):(polarPoint r θ).im=r*sin θ:=by
  unfold polarPoint
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring

theorem disk_re_moment {R:ℝ}(Rp:0≤R):
    (∫z in ball (0:ℂ) R,z.re^2)=π*R^4/4:=by
  rw [polar_disk (fun z:ℂ=>z.re^2) (by fun_prop) Rp]
  have E(r:ℝ):(∫ θ in (0:ℝ)..2*π,(polarPoint r θ).re^2)=r^2*π:=by
    simp_rw [polar_re,mul_pow]
    rw [intervalIntegral.integral_const_mul,integral_cos_sq]
    simp
  simp_rw [E,show ∀r:ℝ,r*(r^2*π)=π*r^3 by intro;ring]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem disk_im_moment {R:ℝ}(Rp:0≤R):
    (∫z in ball (0:ℂ) R,z.im^2)=π*R^4/4:=by
  rw [polar_disk (fun z:ℂ=>z.im^2) (by fun_prop) Rp]
  have E(r:ℝ):(∫ θ in (0:ℝ)..2*π,(polarPoint r θ).im^2)=r^2*π:=by
    simp_rw [polar_im,mul_pow]
    rw [intervalIntegral.integral_const_mul,integral_sin_sq]
    simp
  simp_rw [E,show ∀r:ℝ,r*(r^2*π)=π*r^3 by intro;ring]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem disk_area_moment {R:ℝ}(Rp:0≤R):
    (∫ _ :ℂ in ball (0:ℂ) R,(1:ℝ))=π*R^2:=by
  rw [polar_disk (fun _:ℂ=>1) continuous_const Rp]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  simp_rw [show ∀r:ℝ,r*(2*π)=(2*π)*r by intro;ring]
  rw [intervalIntegral.integral_const_mul]
  have E:∫ x:ℝ in 0..R,x=R^2/2:=by simpa using (integral_pow (n:=1) (a:=0) (b:=R))
  rw [E];ring

def radius(N:ℕ):ℝ:=sqrt (2*N)
def phaseMoment(N:ℕ)(k:ℝ)(f:ℂ→ℝ):ℝ:=
  (∫z in blackEllipse k (radius N),f z)/(2*π)

theorem ellipse_mass(N:ℕ){k:ℝ}(kp:0<k):phaseMoment N k (fun _=>1)=N:=by
  rw [phaseMoment,ellipse_readout kp.ne',radius,disk_area_moment (sqrt_nonneg _),
    sq_sqrt (by positivity)]
  field_simp [pi_ne_zero] <;>ring

theorem ellipse_re_moment(N:ℕ){k:ℝ}(kp:0<k):
    phaseMoment N k (fun z=>z.re^2)=k^2*(N:ℝ)^2/2:=by
  rw [phaseMoment,ellipse_readout kp.ne']
  simp only [squeeze,mul_pow]
  rw [integral_const_mul,radius,disk_re_moment (sqrt_nonneg _),
    show (sqrt (2*(N:ℝ)))^4=(2*(N:ℝ))^2 by
      calc _=((sqrt (2*(N:ℝ)))^2)^2:=by ring
           _=_:=by rw [sq_sqrt (by positivity)] ]
  field_simp [pi_ne_zero] <;>ring

theorem ellipse_im_moment(N:ℕ){k:ℝ}(kp:0<k):
    phaseMoment N k (fun z=>z.im^2)=k⁻¹^2*(N:ℝ)^2/2:=by
  rw [phaseMoment,ellipse_readout kp.ne']
  simp only [squeeze,mul_pow]
  rw [integral_const_mul,radius,disk_im_moment (sqrt_nonneg _),
    show (sqrt (2*(N:ℝ)))^4=(2*(N:ℝ))^2 by
      calc _=((sqrt (2*(N:ℝ)))^2)^2:=by ring
           _=_:=by rw [sq_sqrt (by positivity)] ]
  field_simp [pi_ne_zero] <;>ring

#print axioms ellipse_mass
#print axioms ellipse_re_moment
#print axioms ellipse_im_moment
end AdS5CFT4.Moduli.LLM.Ellipse
