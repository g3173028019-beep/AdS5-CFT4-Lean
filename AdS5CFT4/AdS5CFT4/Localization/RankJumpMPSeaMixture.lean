import AdS5CFT4.Localization.RankJumpMPSeaLimit
import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! An independent compact real measure has the measured limiting
moments: a radius uniformly distributed in [0,1] times the cosine
of a uniformly distributed circle angle. Thus it is a mixture of
arcsines, not a semicircle (and not a single arcsine). -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP
open SchurGas LatitudeCylinder

private theorem wave_real(x:ℝ):LatitudeCylinder.wave x=((2*Real.cos (2*Real.pi*x):ℝ):ℂ):=by
  unfold LatitudeCylinder.wave LatitudeCylinder.char
  rw [show ((1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)=((2*Real.pi*x:ℝ):ℂ)*Complex.I by push_cast;ring,
      show ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)=((- (2*Real.pi*x):ℝ):ℂ)*Complex.I by push_cast;ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  simp [Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem cosine_moment(p:ℕ):
    (∫x,Real.cos (2*Real.pi*x)^p ∂circle)=walk p 0/(2:ℝ)^p:=by
  have H:=LatitudeCylinder.moment p 0
  simp_rw [show -(0:ℤ)=0 by norm_num,LatitudeCylinder.char_zero,mul_one,wave_real,←Complex.ofReal_pow] at H
  have K:(∫x,(((2*Real.cos (2*Real.pi*x))^p:ℝ):ℂ) ∂circle)=
      ((∫x,(2*Real.cos (2*Real.pi*x))^p ∂circle:ℝ):ℂ):=integral_ofReal
  rw [K] at H
  have Q:(∫x,(2*Real.cos (2*Real.pi*x))^p ∂circle)=Annular.walk p 0:=by exact_mod_cast H
  simp_rw [mul_pow,integral_const_mul] at Q
  rw [walk_eq,←Q]
  field_simp <;> ring

def radialMixtureMoment(p:ℕ):ℝ:=
    ∫t in (0:ℝ)..1,∫x,(t*Real.cos (2*Real.pi*x))^p ∂circle

theorem measured_mixture(p:ℕ):
    radialMixtureMoment p=(walk p 0/(2:ℝ)^p)/((p:ℝ)+1):=by
  unfold radialMixtureMoment
  simp_rw [mul_pow,integral_const_mul,cosine_moment]
  rw [intervalIntegral.integral_mul_const,integral_pow]
  simp only [one_pow,zero_pow (by omega:p+1 ≠ 0),sub_zero]
  ring

theorem true_mixture_limit(odd:Bool)(m p:ℕ):
    Tendsto (fun N:ℕ=>seaMoment N odd m p) atTop (𝓝 (radialMixtureMoment p)):=by
  rw [measured_mixture]
  exact seaMoment_limit odd m p

#print axioms measured_mixture
#print axioms true_mixture_limit
end AdS5CFT4.Localization.RankJumpMP
