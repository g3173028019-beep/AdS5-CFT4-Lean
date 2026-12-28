import AdS5CFT4.Perturbative.QSCOmegaSpectralMeasure
import AdS5CFT4.Perturbative.QSCOmegaCutPoisson
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The actual Qω spectral kernel's physical bank difference,
using the exact exponential Cauchy chart and the independent
real affine Poisson limit. No symbolic δ prescription.
The logarithmic approach stays on the correct physical banks. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Protected.ScalarKL (poisson)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem offCut_upper(g x e:ℝ)(E:0<e):OffCut g ((x:ℂ)+I*e):=by
  intro y _ H
  have J:=congrArg Complex.im H
  simp [Complex.add_im,Complex.mul_im,E.ne'] at J

theorem offCut_lower(g x e:ℝ)(E:0<e):OffCut g ((x:ℂ)-I*e):=by
  intro y _ H
  have J:=congrArg Complex.im H
  simp [Complex.sub_im,Complex.mul_im,E.ne'] at J

theorem pole_difference(x y e:ℝ)(E:0<e)(f:ℂ):
    f/((x:ℂ)+I*e-y)-f/((x:ℂ)-I*e-y)=
      (-2*I)*(f*(poisson e (y-x):ℂ)):=by
  have A:(x:ℂ)+I*e-y≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.add_im,Complex.sub_im,Complex.mul_im,E.ne'] at J
  have B:(x:ℂ)-I*e-y≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.sub_im,Complex.mul_im,E.ne'] at J
  have P:((y:ℂ)-(x:ℂ))^2+(e:ℂ)^2≠0:=by exact_mod_cast (show (y-x)^2+e^2≠0 by positivity)
  unfold poisson
  push_cast
  field_simp [A,B,P]
  ring_nf
  simp [I_sq] <;>ring

theorem cauchy_bank_difference(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x e:ℝ)(E:0<e):
    cauchy g f ((x:ℂ)+I*e)-cauchy g f ((x:ℂ)-I*e)=
      (-2*I)*(∫y in cutSegment g,densityInExp f y*(poisson e (y-x):ℂ)):=by
  have A:=cauchy_integrable g G f F _ (offCut_upper g x e E)
  have B:=cauchy_integrable g G f F _ (offCut_lower g x e E)
  unfold cauchy
  rw [←integral_sub A B,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  exact pole_difference x y e E (densityInExp f y)

def cylinderOmega(g:ℝ)(f:ℝ→ℂ)(z:ℂ):ℂ:=sourceMoment g f+I/(2*π)*cauchy g f z

theorem cylinder_bank_jump(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x:ℝ)(X:x∈Ioo (cutLo g) (cutHi g)):
    Tendsto (fun e:ℝ=>cylinderOmega g f ((x:ℂ)+I*e)-cylinderOmega g f ((x:ℂ)-I*e))
      (𝓝[>] 0) (𝓝 (densityInExp f x)):=by
  have H:= (complex_cut_poisson (cutLo g) (cutHi g) x X (densityInExp f)
    (expDensity_continuous g G f F)).const_mul (I/(2*π)*(-2*I))
  have L:(I/(2*π:ℂ)*(-2*I))*((π:ℂ)*densityInExp f x)=densityInExp f x:=by
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]
    ring_nf
    simp [I_sq] <;> ring
  rw [L] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have J:=cauchy_bank_difference g G f F x e E
  unfold cylinderOmega cutSegment at *
  linear_combination -(I/(2*(π:ℂ)))*J

def upperBank(x e:ℝ):ℂ:=Complex.log ((expReal x:ℂ)+I*e)/(2*π)
def lowerBank(x e:ℝ):ℂ:=Complex.log ((expReal x:ℂ)-I*e)/(2*π)

theorem expCoord_upper(x e:ℝ)(E:0<e):expCoord (upperBank x e)=(expReal x:ℂ)+I*e:=by
  have N:(expReal x:ℂ)+I*e≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.add_im,Complex.mul_im,E.ne'] at J
  unfold expCoord upperBank
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)),Complex.exp_log N]

theorem expCoord_lower(x e:ℝ)(E:0<e):expCoord (lowerBank x e)=(expReal x:ℂ)-I*e:=by
  have N:(expReal x:ℂ)-I*e≠0:=by
    intro H
    have J:=congrArg Complex.im H
    simp [Complex.sub_im,Complex.mul_im,E.ne'] at J
  unfold expCoord lowerBank
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)),Complex.exp_log N]

theorem upperBank_limit(x:ℝ):Tendsto (upperBank x) (𝓝[>] 0) (𝓝 (x:ℂ)):=by
  have P:0<expReal x:=Real.exp_pos _
  have C:ContinuousAt (fun e:ℝ=>(expReal x:ℂ)+I*e) 0:=by fun_prop
  have L:ContinuousAt Complex.log (expReal x:ℂ):=continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr P)
  have H:Tendsto (fun e:ℝ=>Complex.log ((expReal x:ℂ)+I*e)/(2*π)) (𝓝[>] 0)
      (𝓝 (Complex.log (expReal x:ℂ)/(2*π))):=by
    apply Tendsto.div_const
    exact L.tendsto.comp (by simpa using C.tendsto.mono_left nhdsWithin_le_nhds)
  have E:Complex.log (expReal x:ℂ)/(2*π)=(x:ℂ):=by
    rw [←Complex.ofReal_log P.le]
    exact_mod_cast logExpReal x
  rw [E] at H
  exact H

theorem lowerBank_limit(x:ℝ):Tendsto (lowerBank x) (𝓝[>] 0) (𝓝 (x:ℂ)):=by
  have P:0<expReal x:=Real.exp_pos _
  have C:ContinuousAt (fun e:ℝ=>(expReal x:ℂ)-I*e) 0:=by fun_prop
  have L:ContinuousAt Complex.log (expReal x:ℂ):=continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr P)
  have H:Tendsto (fun e:ℝ=>Complex.log ((expReal x:ℂ)-I*e)/(2*π)) (𝓝[>] 0)
      (𝓝 (Complex.log (expReal x:ℂ)/(2*π))):=by
    apply Tendsto.div_const
    exact L.tendsto.comp (by simpa using C.tendsto.mono_left nhdsWithin_le_nhds)
  have E:Complex.log (expReal x:ℂ)/(2*π)=(x:ℂ):=by
    rw [←Complex.ofReal_log P.le]
    exact_mod_cast logExpReal x
  rw [E] at H
  exact H

theorem upperBank_im_pos(x e:ℝ)(E:0<e):0<(upperBank x e).im:=by
  let z:ℂ:=(expReal x:ℂ)+I*e
  have P:0<z.im:=by simp [z,Complex.add_im,Complex.mul_im,E]
  have L:0≤z.arg:=Complex.arg_nonneg_iff.mpr P.le
  have A:z.arg≠0:=by
    intro H
    have J:=Complex.sin_arg z
    rw [H,Real.sin_zero] at J
    exact (div_pos P (norm_pos_iff.mpr (by intro Z;rw [Z,Complex.zero_im] at P;exact lt_irrefl _ P))).ne' J.symm
  unfold upperBank
  have C:(2*(π:ℂ))=↑(2*π:ℝ):=by push_cast;rfl
  rw [C,Complex.div_ofReal_im,Complex.log_im]
  exact div_pos (lt_of_le_of_ne L (Ne.symm A)) (by positivity)

theorem lowerBank_im_neg(x e:ℝ)(E:0<e):(lowerBank x e).im<0:=by
  let z:ℂ:=(expReal x:ℂ)-I*e
  have P:z.im<0:=by simp [z,Complex.sub_im,Complex.mul_im,E]
  unfold lowerBank
  have C:(2*(π:ℂ))=↑(2*π:ℝ):=by push_cast;rfl
  rw [C,Complex.div_ofReal_im,Complex.log_im]
  exact div_neg_of_neg_of_pos (Complex.arg_neg_iff.mpr P) (by positivity)

theorem physical_omega_jump(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (x:ℝ)(X:x∈Ioo (-2*g) (2*g)):
    Tendsto (fun e:ℝ=>rawOmega g f (lowerBank x e)-rawOmega g f (upperBank x e))
      (𝓝[>] 0) (𝓝 (-f x)):=by
  have A:expReal x∈Ioo (cutLo g) (cutHi g):=
    ⟨expReal_strictMono X.1,expReal_strictMono X.2⟩
  have H:=(cylinder_bank_jump g G f F (expReal x) A).neg
  unfold densityInExp at H
  rw [logExpReal] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have Z:OffCut g (expCoord (upperBank x e)):=by rw [expCoord_upper x e E];exact offCut_upper _ _ _ E
  have Y:OffCut g (expCoord (lowerBank x e)):=by rw [expCoord_lower x e E];exact offCut_lower _ _ _ E
  rw [actual_omega_cauchy g G f F _ Z,actual_omega_cauchy g G f F _ Y,
    expCoord_upper x e E,expCoord_lower x e E]
  unfold cylinderOmega
  ring

#print axioms cauchy_bank_difference
#print axioms physical_omega_jump
end AdS5CFT4.Perturbative.QSC.Omega
