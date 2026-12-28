import AdS5CFT4.SUSY.BetaContourProfile
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Inversion
/-! # The genuine half-filled XXX candidate density and its Fourier transform.
Reuse the previously verified general complex Euler log-beta Fourier
identity (dimension-independent mathematics only). At a=b=1/2
and after exact real scaling this becomes the actual positive
density 1/(2 cosh πu), not a formal root distribution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.HalfFilled
open Real Complex Set MeasureTheory Filter
open scoped FourierTransform Topology
open AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier
set_option backward.isDefEq.respectTransparency false
def rootDensity (x:ℝ):ℂ:=((1/(2*Real.cosh (π*x)):ℝ):ℂ)
private theorem half_profile (t:ℝ):profile (1/2) (1/2) t=((1/(2*Real.cosh (t/2)):ℝ):ℂ):=by
  have A:0<Real.exp t:=Real.exp_pos _
  have B:0<1+Real.exp t:=by positivity
  have P:Real.sigmoid t=Real.exp t/(1+Real.exp t):=by
    rw [Real.sigmoid_def,Real.exp_neg];field_simp [A.ne',B.ne'];ring
  have Q:1-Real.sigmoid t=1/(1+Real.exp t):=by rw [P];field_simp [B.ne'];ring
  have E:((X t:ℂ)*((1/2:ℝ):ℂ)+(Y t:ℂ)*((1/2:ℝ):ℂ))=
      ((X t/2+Y t/2:ℝ):ℂ):=by push_cast;ring
  unfold profile L
  rw [E,←Complex.ofReal_exp]
  apply congrArg Complex.ofReal
  unfold X Y
  rw [Q,P,Real.log_div A.ne' B.ne',Real.log_div one_ne_zero B.ne',Real.log_exp,Real.log_one]
  rw [show (t-Real.log (1+Real.exp t))/2+(0-Real.log (1+Real.exp t))/2=
    t/2-Real.log (1+Real.exp t) by ring,Real.exp_sub,Real.exp_log B]
  rw [Real.cosh_eq]
  have V:Real.exp (t/2)*Real.exp (t/2)=Real.exp t:=by rw [←Real.exp_add];congr 1;ring
  have W:Real.exp (t/2)*Real.exp (-(t/2))=1:=by rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne']
  have N:0<Real.exp (t/2)+Real.exp (-(t/2)):=by positivity
  field_simp [B.ne',N.ne']
  nlinarith [V,W]
theorem root_profile (x:ℝ):rootDensity x=profile (1/2) (1/2) (2*π*x):=by
  rw [half_profile];unfold rootDensity;rw [show 2*π*x/2=π*x by ring]
theorem root_cont:Continuous rootDensity:=by
  have E:rootDensity=(fun x=>profile (1/2) (1/2) (2*π*x)):=funext root_profile
  rw [E];exact (cp (1/2) (1/2)).comp (by fun_prop)
theorem root_L1:Integrable rootDensity:=by
  have E:rootDensity=(fun x=>profile (1/2) (1/2) (2*π*x)):=funext root_profile
  rw [E]
  exact (MeasureTheory.integrable_comp_mul_left_iff (profile (1/2) (1/2)) (by positivity:(2*π:ℝ)≠0)).mpr (ip (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2))
theorem root_positive (x:ℝ):0<(rootDensity x).re:=by unfold rootDensity;rw [Complex.ofReal_re];positivity
theorem root_even (x:ℝ):rootDensity (-x)=rootDensity x:=by unfold rootDensity;rw [mul_neg,Real.cosh_neg]
end AdS5CFT4.Perturbative.XXX.HalfFilled
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_profile
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_L1
