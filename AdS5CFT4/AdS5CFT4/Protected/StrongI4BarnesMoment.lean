import AdS5CFT4.SUSY.StrongMellinTriangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Actual normalized one-dimensional Barnes moment used in the
supergravity I4 calculation. On p=1/2−2πix, reflection makes the
squared Gamma pair exactly a rescaled beta Fourier profile. The
ordinary measured Fourier transform evaluates its t^p moment.
No contour or summing digamma poles is assumed here. -/
noncomputable section
namespace AdS5CFT4.Protected.StrongI4Barnes
open Real Complex MeasureTheory FourierTransform
open scoped FourierTransform
open AdS5CFT4.SUSY.BetaContour

def K (x:ℝ):ℂ:=pair (1/2) (1/2) x
def scale:ℝ:=4*π^2
def moment (t:ℝ)(x:ℝ):ℂ:=K x^2*Complex.exp (((Real.log t:ℝ):ℂ)*(1/2+freq x))
lemma scale_pos:0<scale:=by unfold scale;positivity
lemma K_reflection (x:ℝ):K x=((π/Real.cosh (2*π^2*x):ℝ):ℂ):=by
  unfold K pair
  push_cast
  rw [show (1/2:ℂ)-freq x=1-((1/2:ℂ)+freq x) by ring,Complex.Gamma_mul_Gamma_one_sub]
  have S:Complex.sin ((π:ℂ)*((1/2:ℂ)+freq x))=(Real.cosh (2*π^2*x):ℂ):=by
    rw [show (π:ℂ)*((1/2:ℂ)+freq x)=((π/2:ℝ):ℂ)+(-((2*π^2*x:ℝ):ℂ))*Complex.I by unfold freq;push_cast;ring,
      Complex.sin_add_mul_I,Complex.cosh_neg,Complex.sinh_neg,←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_cosh,←Complex.ofReal_sinh]
    simp
  rw [S,Complex.ofReal_cosh]; push_cast; rfl
lemma profile11 (y:ℝ):profile 1 1 y=((1/(4*(Real.cosh (y/2))^2):ℝ):ℂ):=by
  have H:=cpull (1:ℂ) 1 y
  have E:profile 1 1 y=((sigmoid y*(1-sigmoid y):ℝ):ℂ):=by
    simpa [profile,Complex.real_smul] using H.symm
  rw [E];congr 1
  have J:Real.exp (-y)=(Real.exp (y/2))⁻¹^2:=by
    rw [show -y=-(y/2)+(-(y/2)) by ring,Real.exp_add,Real.exp_neg,pow_two]
  unfold sigmoid
  rw [J,Real.cosh_eq,Real.exp_neg]
  have e:0<Real.exp (y/2):=Real.exp_pos _
  field_simp [e.ne',show 1+(Real.exp (y/2))⁻¹^2≠0 by positivity,show Real.exp (y/2)+(Real.exp (y/2))⁻¹≠0 by positivity] <;>ring
lemma K_profile (x:ℝ):K x^2=(scale:ℂ)*profile 1 1 (scale*x):=by
  rw [K_reflection,profile11]
  have E:scale*x/2=2*π^2*x:=by unfold scale;ring
  rw [E];push_cast;unfold scale;push_cast
  field_simp [show (Real.cosh (2*π^2*x):ℂ)≠0 by exact_mod_cast (Real.cosh_pos _).ne'] <;>ring

theorem actual_moment_L1 (t:ℝ):Integrable (moment t):=by
  have H:Integrable (fun x:ℝ=>K x^2):=by
    have E:=((ip (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ))).comp_mul_left' scale_pos.ne').const_mul (scale:ℂ)
    exact E.congr (ae_of_all _ (fun x=>(K_profile x).symm))
  have C:Continuous (fun x:ℝ=>Complex.exp (((Real.log t:ℝ):ℂ)*(1/2+freq x))):=by unfold freq;fun_prop
  unfold moment
  apply (H.norm.mul_const (Real.exp (Real.log t/2))).mono' (H.aestronglyMeasurable.mul C.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply];rw [norm_mul,Complex.norm_exp]
  have E:((((Real.log t:ℝ):ℂ)*(1/2+freq x))).re=Real.log t/2:=by unfold freq;simp [Complex.mul_re,Complex.add_re] <;> ring
  rw [E]
lemma moment_to_pair (t:ℝ): (∫ x:ℝ,moment t x)= (Real.exp (Real.log t/2):ℂ)*pair 1 1 (Real.log t/scale):=by
  let g:ℝ→ℂ:=fun y=>Complex.exp (freq y*((Real.log t/scale:ℝ):ℂ))*profile 1 1 y
  have H:=Measure.integral_comp_mul_left g scale
  have E:(∫x:ℝ,g (scale*x))=(scale⁻¹:ℝ) • (∫y:ℝ,g y):=by simpa [abs_of_pos scale_pos] using H
  have A:(∫y:ℝ,g y)=pair 1 1 (Real.log t/scale):=by
    rw [pair_ft (by norm_num) (by norm_num),show (1:ℝ)+1=2 by norm_num,show Real.Gamma 2=1 by rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one] <;> ring,Complex.ofReal_one,one_mul,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae;filter_upwards with y
    unfold g freq;rw [smul_eq_mul];congr 1;push_cast;ring
  have B:(∫x:ℝ,moment t x)=(Real.exp (Real.log t/2):ℂ)*(scale:ℂ)*(∫x:ℝ,g (scale*x)):=by
    rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards with x
    unfold moment g freq
    rw [K_profile,show ((Real.log t:ℝ):ℂ)*(1/2+(((-2*π*x:ℝ):ℂ)*Complex.I))=((Real.log t/2:ℝ):ℂ)+(((-2*π*(scale*x):ℝ):ℂ)*Complex.I)*((Real.log t/scale:ℝ):ℂ) by
      push_cast;field_simp [scale_pos.ne'] <;> ring,Complex.exp_add,←Complex.ofReal_exp]
    ring
  rw [B,E,A,Complex.real_smul]
  push_cast;field_simp [scale_pos.ne'] <;> ring
lemma pair11 (y:ℝ)(hy:0<y):pair 1 1 (-y/(2*π))=((π*y/Real.sinh (π*y):ℝ):ℂ):=by
  let z:ℂ:=(y:ℂ)*Complex.I
  have Z:z≠0:=mul_ne_zero (by exact_mod_cast hy.ne') Complex.I_ne_zero
  have E:freq (-y/(2*π))=z:=by unfold freq z;push_cast;field_simp [Real.pi_ne_zero] <;> ring
  unfold pair;rw [E];push_cast
  rw [show (1:ℂ)+z=z+1 by ring,Complex.Gamma_add_one _ Z,mul_assoc,Complex.Gamma_mul_Gamma_one_sub]
  have S:Complex.sin ((π:ℂ)*z)=(Real.sinh (π*y):ℂ)*Complex.I:=by
    unfold z;rw [show (π:ℂ)*((y:ℂ)*Complex.I)=((π*y:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.sin_mul_I,←Complex.ofReal_sinh]
  rw [S]
  have N:(Real.sinh (π*y):ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)).ne'
  unfold z;push_cast;field_simp [N,Complex.I_ne_zero] <;>ring

theorem actual_Barnes_moment (t:ℝ)(ht:0<t)(h1:t<1):(∫x:ℝ,moment t x)=((-t*Real.log t/(1-t):ℝ):ℂ):=by
  have P:0< -(Real.log t)/(2*π):=div_pos (neg_pos.mpr (Real.log_neg ht h1)) (by positivity)
  have E:Real.log t/scale= -(-(Real.log t)/(2*π))/(2*π):=by unfold scale;field_simp [Real.pi_ne_zero] <;> ring
  have J:π*(-Real.log t/(2*π))= -Real.log t/2:=by field_simp [Real.pi_ne_zero] <;> ring
  rw [moment_to_pair,E,pair11 _ P,←Complex.ofReal_mul]
  congr 1
  rw [J,Real.sinh_eq]
  have A:Real.exp (Real.log t/2)^2=t:=by rw [pow_two,←Real.exp_add,show Real.log t/2+Real.log t/2=Real.log t by ring,Real.exp_log ht]
  rw [show -Real.log t/2=-(Real.log t/2) by ring,Real.exp_neg,neg_neg,←mul_div_assoc]
  let a:=Real.exp (Real.log t/2)
  have N:a≠0:=(Real.exp_pos _).ne'
  have D:a⁻¹-a≠0:=by
    intro h
    have Q:=congrArg (fun u:ℝ=>u*a) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ N,←pow_two,A] at Q;linarith
  change a*(-(Real.log t/2))/((a⁻¹-a)/2)=_
  calc
   _= -a^2*Real.log t/(1-a^2):=by field_simp [N,D,show 1-a^2≠0 by rw [A];linarith]<;>ring
   _=_:=by rw [A]
#print axioms actual_moment_L1
#print axioms moment_to_pair
#print axioms actual_Barnes_moment
end AdS5CFT4.Protected.StrongI4Barnes
