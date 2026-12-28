import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! Actual i-periodic coth kernel of the Qω spectral integral,
1504.06640v3 Eq.(3.5). The exponential coordinate maps the
physical finite rapidity cut to a positive real segment.
Its kernel equals the ordinary Cauchy kernel with a genuine
Jacobian, rather than an assumed Sokhotski pole replacement. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

def expCoord(u:ℂ):ℂ:=Complex.exp (2*(π:ℂ)*u)
def expReal(v:ℝ):ℝ:=Real.exp (2*π*v)

theorem expCoord_real(v:ℝ):expCoord (v:ℂ)=(expReal v:ℂ):=by
  unfold expCoord expReal
  rw [Complex.ofReal_exp]
  push_cast
  ring

theorem expCoord_period(u:ℂ):expCoord (u+I)=expCoord u:=by
  unfold expCoord
  rw [mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

def omegaKernel(u:ℂ)(v:ℝ):ℂ:=Complex.coth ((π:ℂ)*(u-v))

theorem coth_exp(z:ℂ)(Z:Complex.exp (2*z)≠1):
    Complex.coth z=(Complex.exp (2*z)+1)/(Complex.exp (2*z)-1):=by
  have E:(Complex.exp z+Complex.exp (-z))*Complex.exp z=Complex.exp (2*z)+1:=by
    rw [add_mul,←Complex.exp_add,←Complex.exp_add,show -z+z=0 by ring,
      show z+z=2*z by ring,Complex.exp_zero]
  have F:(Complex.exp z-Complex.exp (-z))*Complex.exp z=Complex.exp (2*z)-1:=by
    rw [sub_mul,←Complex.exp_add,←Complex.exp_add,show -z+z=0 by ring,
      show z+z=2*z by ring,Complex.exp_zero]
  have N:Complex.exp z-Complex.exp (-z)≠0:=by
    intro A
    rw [A,zero_mul] at F
    exact Z (sub_eq_zero.mp F.symm)
  unfold Complex.coth Complex.cosh Complex.sinh
  rw [←E,←F]
  field_simp [N,Complex.exp_ne_zero z]

theorem omega_kernel_exp(u:ℂ)(v:ℝ)(Z:expCoord u≠(expReal v:ℂ)):
    omegaKernel u v=1+2*(expReal v:ℂ)/(expCoord u-(expReal v:ℂ)):=by
  have T:Complex.exp (2*((π:ℂ)*(u-v)))=expCoord u/(expReal v:ℂ):=by
    rw [show 2*((π:ℂ)*(u-v))=2*(π:ℂ)*u-2*(π:ℂ)*(v:ℂ) by ring,
      Complex.exp_sub]
    rw [show Complex.exp (2*(π:ℂ)*(v:ℂ))=expCoord (v:ℂ) from rfl,expCoord_real]
    rfl
  have N:(expReal v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have A:Complex.exp (2*((π:ℂ)*(u-v)))≠1:=by
    rw [T]
    intro E
    apply Z
    simpa using (div_eq_iff N).mp E
  unfold omegaKernel
  rw [coth_exp _ A,T]
  have V:expCoord u-(expReal v:ℂ)≠0:=sub_ne_zero.mpr Z
  have W:expCoord u/(expReal v:ℂ)-1≠0:=by
    rw [←T]
    exact sub_ne_zero.mpr A
  field_simp [N,V,W]
  ring

theorem omega_kernel_period(u:ℂ)(v:ℝ):omegaKernel (u+I) v=omegaKernel u v:=by
  unfold omegaKernel Complex.coth
  rw [show (π:ℂ)*(u+I-v)=(π:ℂ)*(u-v)+π*I by ring,
    Complex.cosh_add_pi_mul_I,Complex.sinh_add_pi_mul_I,neg_div_neg_eq]

def cutLo(g:ℝ):ℝ:=expReal (-2*g)
def cutHi(g:ℝ):ℝ:=expReal (2*g)
def cutSegment(g:ℝ):Set ℝ:=Icc (cutLo g) (cutHi g)
def rapiditySegment(g:ℝ):Set ℝ:=Icc (-2*g) (2*g)

theorem expReal_strictMono:StrictMono expReal:=by
  intro a b H
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left H (by positivity))

theorem expReal_jet(v:ℝ):HasDerivAt expReal (2*π*expReal v) v:=by
  have A:HasDerivAt (fun x:ℝ=>2*π*x) (2*π) v:=by simpa using ((hasDerivAt_id v).const_mul (2*π))
  have H:HasDerivAt (Real.exp ∘ (fun x:ℝ=>2*π*x)) (Real.exp (2*π*v)*(2*π)) v:=
    (Real.hasDerivAt_exp (2*π*v)).comp v A
  change HasDerivAt expReal (expReal v*(2*π)) v at H
  rwa [mul_comm] at H

theorem expReal_image(g:ℝ)(G:0<g):expReal '' rapiditySegment g=cutSegment g:=by
  ext y
  constructor
  · rintro ⟨v,V,rfl⟩
    exact ⟨expReal_strictMono.monotone V.1,expReal_strictMono.monotone V.2⟩
  · intro Y
    have Y0:0<y:=lt_of_lt_of_le (Real.exp_pos _) Y.1
    let v:=Real.log y/(2*π)
    have E:expReal v=y:=by
      unfold expReal v
      rw [mul_div_cancel₀ _ (by positivity:(2*π:ℝ)≠0),Real.exp_log Y0]
    refine ⟨v,⟨?_,?_⟩,E⟩
    · apply expReal_strictMono.le_iff_le.mp
      rw [E]
      exact Y.1
    · apply expReal_strictMono.le_iff_le.mp
      rw [E]
      exact Y.2

theorem logExpReal(v:ℝ):Real.log (expReal v)/(2*π)=v:=by
  unfold expReal
  rw [Real.log_exp,mul_div_cancel_left₀ _ (by positivity:(2*π:ℝ)≠0)]

#print axioms omega_kernel_exp
#print axioms omega_kernel_period
#print axioms expReal_image
end AdS5CFT4.Perturbative.QSC.Omega
