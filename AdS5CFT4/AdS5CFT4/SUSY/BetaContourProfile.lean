import AdS4CFT3.MellinContactDoubleFourier
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Fourier.Inversion

/-! # Complex log-beta densities for the four-dimensional integrated Mellin contour
Both exponents may be complex. Pull back the genuine Euler integral
along σ:R→(0,1), then move the Fourier phase into opposite imaginary
shifts. The noncompact contour is not a finite residue prescription. -/
open Real Set MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology
noncomputable section
namespace AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier

def X (x:ℝ):=log (sigmoid x)
def Y (x:ℝ):=log (1-sigmoid x)
def L (a b:ℂ)(x:ℝ):=Complex.exp ((X x:ℂ)*a+(Y x:ℂ)*b)
def ratio (a b:ℂ):=Complex.Gamma a*Complex.Gamma b/Complex.Gamma (a+b)
def freq (x:ℝ):ℂ:=((-2*π*x:ℝ):ℂ)*Complex.I
def profile (a b:ℝ):=L (a:ℂ) (b:ℂ)

theorem logit (x:ℝ):X x-Y x=x := by
  have P:=sigmoid_pos x
  have H:sigmoid x*exp (-x)=1-sigmoid x:=(sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  unfold X Y;rw [←H,log_mul P.ne' (exp_pos _).ne',log_exp];ring

theorem cpull (a b:ℂ)(x:ℝ):
    (sigmoid x*(1-sigmoid x)) • ((sigmoid x:ℂ)^(a-1)*(1-(sigmoid x:ℂ))^(b-1))=L a b x := by
  let p:=sigmoid x;let q:=1-p
  have hp:0<p:=sigmoid_pos x;have hq:0<q:=sub_pos.mpr (sigmoid_lt_one x)
  change (p*q) • ((p:ℂ)^(a-1)*(1-(p:ℂ))^(b-1))=_
  have C:1-(p:ℂ)=(q:ℂ):=by unfold q;push_cast;rfl
  have J:((p*q:ℝ):ℂ)=Complex.exp ((log p:ℂ)+(log q:ℂ)) := by
    rw [Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp,exp_log hp,exp_log hq];push_cast;rfl
  rw [Complex.real_smul,J,C,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),←Complex.ofReal_log hp.le,
    ←Complex.ofReal_log hq.le,←Complex.exp_add,←Complex.exp_add]
  unfold L;congr 1;change _=(log p:ℂ)*a+(log q:ℂ)*b;ring

theorem euler {a b:ℂ}(ha:0<a.re)(hb:0<b.re): (∫x,L a b x)=ratio a b := by
  let g (y:ℝ):=(y:ℂ)^(a-1)*(1-(y:ℂ))^(b-1)
  have H:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ) MeasurableSet.univ
    (fun x _↦(hasDerivAt_sigmoid x).hasDerivWithinAt) (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at H
  have E:(∫x,L a b x)=Complex.betaIntegral a b:=by
    unfold Complex.betaIntegral;rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (Eventually.of_forall (fun x↦(cpull a b x).symm))).trans H.symm
  rw [E,Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb];rfl

theorem integral_profile {a b:ℝ}(ha:0<a)(hb:0<b):
    (∫x,profile a b x)=((Gamma a*Gamma b/Gamma (a+b):ℝ):ℂ):=by
  rw [profile,euler ha hb,ratio,←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal];push_cast;rfl
theorem ip {a b:ℝ}(ha:0<a)(hb:0<b):Integrable (profile a b):=by
  apply Integrable.of_integral_ne_zero
  rw [integral_profile ha hb];exact Complex.ofReal_ne_zero.mpr (div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))).ne'
theorem cp (a b:ℝ):Continuous (profile a b):=by
  unfold profile L X Y
  have A:=continuous_sigmoid.log (fun x↦(sigmoid_pos x).ne')
  have B:=(continuous_const.sub continuous_sigmoid).log (fun x↦(sub_pos.mpr (sigmoid_lt_one x)).ne')
  exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp A).mul_const _).add ((Complex.continuous_ofReal.comp B).mul_const _))

theorem transform {a b:ℝ}(ha:0<a)(hb:0<b)(ξ:ℝ):
    𝓕 (profile a b) ξ=ratio ((a:ℂ)+freq ξ) ((b:ℂ)-freq ξ) := by
  rw [formula,←euler (by simpa [freq] using ha) (by simpa [freq] using hb)]
  apply integral_congr_ae;filter_upwards with x
  unfold profile L phase;rw [←Complex.exp_add];congr 1
  have H:((X x:ℂ)-(Y x:ℂ))=x:=by exact_mod_cast logit x
  unfold freq;push_cast;linear_combination (-2*(π:ℂ)*ξ*Complex.I)*(-H)

theorem flip (a b x:ℝ):profile a b (-x)=profile b a x:=by
  unfold profile L X Y;rw [sigmoid_neg,sub_sub_cancel,add_comm]
theorem combine (a b c d x:ℝ):profile a b x*profile c d x=profile (a+c) (b+d) x:=by
  unfold profile L;rw [←Complex.exp_add];congr 1;push_cast;ring

#print axioms transform
end AdS5CFT4.SUSY.BetaContour
