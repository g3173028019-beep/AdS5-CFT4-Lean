import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
/-! # Exact nonzero-recoil Fourier heat and Schwinger generator
Restore the genuine 2d Fourier product, not an unregulated oscillatory
Bessel moment. For η∈(−1,0) the original positive-impact radial power has
a Gamma/Schwinger representation; changing reciprocal heat scale gives
an absolutely convergent scalar Mellin integral at nonzero recoil y.
The order of the heat Fourier transform and this scalar integration is
explicit. No Fubini assertion about the unregulated non-L¹ Fourier
integrand at zero impact or the endpoint Born delta. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.SUSY.RecoilHeat
def wave (b t:ℂ)(x:ℝ):ℂ:=Complex.exp (-b*(x:ℂ)^2+t*(x:ℂ)*Complex.I)
def heatAt(s t:ℝ):ℂ:=
  1/(4*(π:ℂ))*(∫x:ℝ×ℝ,wave (1/(4*(s:ℂ))) (t:ℂ) x.1*wave (1/(4*(s:ℂ))) 0 x.2 ∂(volume.prod volume))
def heat(s:ℝ):ℂ:=heatAt s 1
theorem wave_integral {b:ℝ}(hb:0<b)(t:ℝ):
    (∫x:ℝ,wave (b:ℂ) (t:ℂ) x)=(π/(b:ℂ))^(1/2:ℂ)*Complex.exp (-(t:ℂ)^2/(4*(b:ℂ))):=by
  have N:(-(b:ℂ)).re<0:=by simpa using hb
  have H:=integral_cexp_quadratic (b:= -(b:ℂ)) N ((t:ℂ)*Complex.I) 0
  have F:(fun x:ℝ↦wave (b:ℂ) t x)=fun x:ℝ↦Complex.exp (-(b:ℂ)*(x:ℂ)^2+((t:ℂ)*Complex.I)*x+0):=by
    ext x;unfold wave;congr 1;ring
  rw [F,H,neg_neg,zero_sub,mul_pow,Complex.I_sq]
  congr 2;field_simp [show (b:ℂ)≠0 by exact_mod_cast hb.ne'] <;>ring
theorem cartesianAt {s:ℝ}(h:0<s)(t:ℝ):heatAt s t=(s*exp (-s*t^2):ℝ):=by
  let b:ℝ:=1/(4*s)
  have B:0<b:=by dsimp [b];positivity
  have Q:(b:ℂ)=1/(4*(s:ℂ)):=by simp [b]
  have C:(b:ℂ)≠0:=by exact_mod_cast B.ne'
  have H:(π/(b:ℂ))^(1/2:ℂ)*(π/(b:ℂ))^(1/2:ℂ)=π/(b:ℂ):=by
    rw [←pow_two,←Complex.cpow_mul_nat];norm_num
  unfold heatAt;rw [←Q,integral_prod_mul,wave_integral B t,show (0:ℂ)=((0:ℝ):ℂ) by norm_cast,wave_integral B 0]
  simp only [Complex.ofReal_zero,zero_pow (by decide:2≠0),neg_zero,zero_div,Complex.exp_zero,mul_one]
  rw [show (1/(4*(π:ℂ)))*(((π/(b:ℂ))^(1/2:ℂ)*Complex.exp (-(t:ℂ)^2/(4*(b:ℂ))))*(π/(b:ℂ))^(1/2:ℂ))=(1/(4*(π:ℂ)))*((π/(b:ℂ))^(1/2:ℂ)*(π/(b:ℂ))^(1/2:ℂ))*Complex.exp (-(t:ℂ)^2/(4*(b:ℂ))) by ring,H,Q]
  push_cast
  have U:(s:ℂ)≠0:=by exact_mod_cast h.ne'
  have E:-(t:ℂ)^2/(4*(1/(4*(s:ℂ))))=-(s:ℂ)*(t:ℂ)^2:=by field_simp [U] <;>ring
  rw [E];field_simp [U,Complex.ofReal_ne_zero.mpr pi_ne_zero] <;>ring
theorem cartesian {s:ℝ}(h:0<s):heat s=(s*exp (-s):ℝ):=by
  unfold heat;simpa using cartesianAt h 1
theorem original {η b:ℝ}(hη:η<0)(b0:0<b):
    (b^η)= (∫t in Ioi (0:ℝ),t^(-η-1)*exp (-(b*t)))/Gamma (-η):=by
  rw [integral_rpow_mul_exp_neg_mul_Ioi (neg_pos.mpr hη) b0,Real.div_rpow (by norm_num:0≤(1:ℝ)) b0.le,Real.one_rpow,Real.rpow_neg b0.le]
  field_simp [(Gamma_pos_of_pos (neg_pos.mpr hη)).ne',(Real.rpow_pos_of_pos b0 η).ne'] <;>ring
def mellin(η y γ:ℝ):ℝ:=y*exp (2*γ*η)/Gamma (-η)*(∫t in Ioi (0:ℝ),t^η*exp (-(y*t)))
theorem value {η y:ℝ}(γ:ℝ)(hη:-1<η)(η0:η<0)(hy:0<y):
    mellin η y γ= -η*exp (2*γ*η)*y^(-η)*Gamma (1+η)/Gamma (1-η):=by
  have A:0<η+1:=by linarith
  have G:Gamma (-η)≠0:=(Gamma_pos_of_pos (neg_pos.mpr η0)).ne'
  have K:Gamma (1-η)= -η*Gamma (-η):=by
    rw [show 1-η=(-η)+1 by ring,Gamma_add_one (neg_ne_zero.mpr η0.ne)]
  have P:(1/y)^(η+1)=y^(-η)/y:=by
    rw [Real.div_rpow (by norm_num:0≤(1:ℝ)) hy.le,Real.one_rpow,Real.rpow_add hy,Real.rpow_one,Real.rpow_neg hy.le]
    ring
  unfold mellin;rw [show (fun t:ℝ↦t^η*exp (-(y*t)))=(fun t↦t^(η+1-1)*exp (-(y*t))) by ext t;rw [show η+1-1=η by ring],integral_rpow_mul_exp_neg_mul_Ioi A hy,P,K]
  rw [show 1+η=η+1 by ring];field_simp [G,η0.ne,hy.ne'] <;>ring

#print axioms cartesianAt
#print axioms original
#print axioms value
end AdS5CFT4.SUSY.RecoilHeat
