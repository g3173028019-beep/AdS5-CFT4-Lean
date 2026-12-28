import AdS5CFT4.Perturbative.GiantMagnonFluctJet
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual compact coordinate X of radius R. A momentum mode is
a scalar plane wave on the covering line; periodicity on the
physical circle is exactly the integer quantization condition.
The free compact boson interpretation is the physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex Real
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (plane plane_jet)

def circleWave(p x:ℝ):ℂ:=plane p x
def period(R:ℝ):ℝ:=2*Real.pi*R

theorem circleWave_add(p x y:ℝ):circleWave p (x+y)=circleWave p x*circleWave p y:=by
  unfold circleWave plane
  push_cast
  rw [←Complex.exp_add]
  congr 1
  ring

theorem wave_periodic_iff {R:ℝ}(hR:0<R)(p:ℝ):
    Function.Periodic (circleWave p) (period R) ↔ ∃n:ℤ,p=(n:ℝ)/R:=by
  constructor
  · intro h
    have H:circleWave p (period R)=1:=by
      simpa [circleWave,plane] using h 0
    unfold circleWave plane period at H
    obtain ⟨n,Hn⟩:=Complex.exp_eq_one_iff.mp H
    have V:=congrArg Complex.im Hn
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,Complex.ofReal_mul] at V
    norm_num at V
    refine ⟨n,(eq_div_iff hR.ne').mpr ?_⟩
    apply (mul_left_cancel₀ (show 2*Real.pi≠0 by positivity))
    linear_combination V
  · rintro ⟨n,rfl⟩ x
    rw [circleWave_add]
    suffices circleWave ((n:ℝ)/R) (period R)=1 by rw [this,mul_one]
    unfold circleWave plane period
    have H:I*((((n:ℝ)/R):ℝ):ℂ)*((2*Real.pi*R:ℝ):ℂ)=
        (n:ℂ)*(2*Real.pi*I):=by
      push_cast
      field_simp [show (R:ℂ)≠0 by exact_mod_cast hR.ne']
      <;>ring
    rw [H,Complex.exp_int_mul_two_pi_mul_I]

theorem momentum_jet (p x:ℝ):HasDerivAt (circleWave p) (I*p*circleWave p x) x:=
  plane_jet p x

theorem momentum_operator (p x:ℝ):
    -I*deriv (circleWave p) x=(p:ℂ)*circleWave p x:=by
  rw [(momentum_jet p x).deriv]
  linear_combination -(p:ℂ)*circleWave p x*Complex.I_sq

def circleMode(R:ℝ)(n:ℤ)(x:ℝ):ℂ:=circleWave ((n:ℝ)/R) x

theorem mode_periodic {R:ℝ}(hR:0<R)(n:ℤ):
    Function.Periodic (circleMode R n) (period R):=
  (wave_periodic_iff hR _).mpr ⟨n,rfl⟩

theorem mode_momentum (R:ℝ)(n:ℤ)(x:ℝ):
    -I*deriv (circleMode R n) x=((n:ℝ)/R:ℝ)*circleMode R n x:=
  momentum_operator ((n:ℝ)/R) x

#print axioms wave_periodic_iff
#print axioms mode_momentum
end AdS5CFT4.Perturbative.Narain
