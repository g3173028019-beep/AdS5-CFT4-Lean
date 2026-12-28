import AdS5CFT4.SUSY.BackToBackFourierHeat
import AdS5CFT4.SUSY.BackToBackAzimuth
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # Genuine radial Hankel transform from Cartesian Fourier heat
Recovered the exact final Gaussian proof tail. The missing initial
polar-coordinate argument is reconstructed using the physical
two-dimensional polar volume Jacobian, absolute integrability, and
the actual J₀ angular characteristic. -/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.RecoilHankel
open RecoilHeat RecoilAzimuth
def cart(b:ℝ)(p:ℝ×ℝ):ℝ:=exp (-b*(p.1^2+p.2^2))*cos p.1
def rad(b:ℝ)(p:ℝ×ℝ):ℝ:=p.1*exp (-b*p.1^2)*cos (p.1*cos p.2)
theorem azimuth(r:ℝ):(∫θ in Ioo (-π) π,cos (r*cos θ))=2*π*J r:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
  have C:Continuous (fun θ:ℝ↦cos (r*cos θ)):=by fun_prop
  have H:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) (-π) 0) (C.intervalIntegrable (μ:=volume) 0 π)
  rw [←H]
  have R:(∫θ in -π..(0:ℝ),cos (r*cos θ))=∫θ in (0:ℝ)..π,cos (r*cos θ):=by
    have X:=intervalIntegral.integral_comp_neg (f:=fun θ:ℝ↦cos (r*cos θ)) (a:=(0:ℝ)) (b:=π)
    simpa [cos_neg] using X.symm
  rw [R];unfold J;field_simp [pi_ne_zero];ring
theorem polar {b:ℝ}(B:0<b):
    (∫x:ℝ×ℝ,cart b x)=2*π*(∫r in Ioi (0:ℝ),r*exp (-b*r^2)*J r):=by
  have Z:Integrable (fun r:ℝ↦r*exp (-b*r^2)) (volume.restrict (Ioi (0:ℝ))):=by
    change IntegrableOn (fun r:ℝ↦r*exp (-b*r^2)) (Ioi 0) volume
    simpa only [Real.rpow_one] using (integrableOn_rpow_mul_exp_neg_mul_sq B (by norm_num : -1<(1:ℝ)))
  have A:Integrable (fun _ :ℝ↦(1:ℝ)) (volume.restrict (Ioo (-π) π)):=integrableOn_const (by simp)
  have I:Integrable (rad b) ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))):=by
    apply ((Z.norm).mul_prod A).mono' (by unfold rad;fun_prop)
    exact ae_of_all _ (fun x↦by simp [rad,abs_mul,abs_of_pos (exp_pos _)] <;>exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
  rw [←integral_comp_polarCoord_symm (cart b),polarCoord_target]
  have F(p:ℝ×ℝ):p.1 • cart b (polarCoord.symm p)=rad b p:=by
    change p.1*(exp (-b*((p.1*cos p.2)^2+(p.1*sin p.2)^2))*cos (p.1*cos p.2))=_
    have S:(p.1*cos p.2)^2+(p.1*sin p.2)^2=p.1^2:=by linear_combination p.1^2*(sin_sq_add_cos_sq p.2)
    rw [S];unfold rad;ring
  have I':IntegrableOn (rad b) (Ioi (0:ℝ) ×ˢ Ioo (-π) π) (volume.prod volume):=by
    unfold IntegrableOn;rw [←Measure.prod_restrict];exact I
  simp_rw [F];rw [Measure.volume_eq_prod,setIntegral_prod _ I',←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro r _;dsimp only
  rw [show (fun θ:ℝ↦rad b (r,θ))=fun θ↦(r*exp (-b*r^2))*cos (r*cos θ) by rfl,integral_const_mul,azimuth];ring
theorem gaussian {s:ℝ}(h:0<s):
    (1/2:ℝ)*(∫r in Ioi (0:ℝ),r*exp (-(1/(4*s))*r^2)*J r)=s*exp (-s):=by
  let b:ℝ:=1/(4*s)
  have B:0<b:=by dsimp [b];positivity
  have WW(t:ℝ)(x:ℝ):wave (b:ℂ) t x=Complex.exp ((t*x:ℝ)*Complex.I)*(exp (-b*x^2):ℝ):=by
    unfold wave;rw [Complex.ofReal_exp,←Complex.exp_add];push_cast;congr 1;ring
  have A(t:ℝ):Integrable (wave (b:ℂ) t):=by
    apply (integrable_exp_neg_mul_sq B).mono' (by unfold wave;fun_prop)
    apply ae_of_all;intro x;change ‖wave (b:ℂ) t x‖≤exp (-b*x^2)
    rw [WW,Complex.norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  let f(x:ℝ×ℝ):=wave (b:ℂ) 1 x.1*wave (b:ℂ) 0 x.2
  have ID(x:ℝ×ℝ):(f x).re=cart b x:=by
    change (wave (b:ℂ) 1 x.1*wave (b:ℂ) 0 x.2).re=_
    have W1 : wave (b:ℂ) 1 x.1=Complex.exp ((x.1:ℂ)*Complex.I)*(exp (-b*x.1^2):ℝ):=by simpa only [one_mul,Complex.ofReal_one] using WW 1 x.1
    have W0 : wave (b:ℂ) 0 x.2=(exp (-b*x.2^2):ℝ):=by simpa only [zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] using WW 0 x.2
    rw [W1,W0]
    simp only [cart,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
    rw [mul_assoc,←exp_add,mul_comm];congr 2 <;>ring
  have V:=congrArg Complex.re (cartesian h)
  have X:(∫x,f x ∂(volume.prod volume)).re=(∫x:ℝ×ℝ,cart b x):=by
    have R:(∫x,(f x).re ∂(volume.prod volume))=(∫x,f x ∂(volume.prod volume)).re:=integral_re ((A 1).mul_prod (A 0))
    rw [←R,←Measure.volume_eq_prod];exact integral_congr_ae (ae_of_all _ ID)
  change (heat s).re = _ at V
  unfold heat heatAt at V
  have b0:(b:ℂ)=1/(4*(s:ℂ)):=by simp [b]
  rw [←b0] at V
  change (1/(4*(π:ℂ))*(∫x,f x ∂(volume.prod volume))).re=(s*exp (-s):ℝ) at V
  have K:(1/(4*(π:ℂ)))=((1/(4*π):ℝ):ℂ):=by push_cast;rfl
  rw [K,Complex.re_ofReal_mul,X,polar B] at V
  dsimp [b] at V;field_simp [pi_ne_zero] at V ⊢;linarith
#print axioms polar
#print axioms gaussian
end AdS5CFT4.SUSY.RecoilHankel
