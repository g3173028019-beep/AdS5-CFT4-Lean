import AdS5CFT4.Perturbative.NarainAffineCocycle
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Real measured angle-parametrized complex unit circle
residue of the homogeneous Laurent central term. The m δ
coefficient in the affine cocycle is an actual mode integral
of z^n ∂z(z^m), not a freely selected central extension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex MeasureTheory

def unitLoop(θ:ℝ):ℂ:=cexp (I*(θ:ℂ))

theorem unitLoop_ne(θ:ℝ):unitLoop θ≠0:=Complex.exp_ne_zero _

def angleResidue(k:ℤ):ℂ:=
  (∫θ in (0:ℝ)..2*Real.pi,cexp (I*(k:ℂ)*(θ:ℂ)))/(2*Real.pi)

theorem measured_residue(k:ℤ):angleResidue k=if k=0 then 1 else 0:=by
  unfold angleResidue
  by_cases h:k=0
  · subst k
    simp
  · rw [if_neg h]
    have H:I*(k:ℂ)≠0:=mul_ne_zero I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex H]
    push_cast
    have E:I*(k:ℂ)*(2*Real.pi:ℂ)=(k:ℂ)*(2*Real.pi*I):=by ring
    rw [E,Complex.exp_int_mul_two_pi_mul_I,mul_zero,Complex.exp_zero,sub_self,zero_div,zero_div]

def modeResidue(m n:ℤ):ℂ:=
  (∫θ in (0:ℝ)..2*Real.pi,
    unitLoop θ^n*deriv (fun z:ℂ=>z^m) (unitLoop θ)*unitLoop θ)/(2*Real.pi)

theorem mode_residue_eq(m n:ℤ):modeResidue m n=(m:ℂ)*angleResidue (m+n):=by
  have H(θ:ℝ):unitLoop θ^n*deriv (fun z:ℂ=>z^m) (unitLoop θ)*unitLoop θ=
      (m:ℂ)*cexp (I*((m+n:ℤ):ℂ)*(θ:ℂ)):=by
    rw [(hasDerivAt_zpow m (unitLoop θ) (Or.inl (unitLoop_ne θ))).deriv]
    have E:unitLoop θ^n*((m:ℂ)*unitLoop θ^(m-1))*unitLoop θ=
      (m:ℂ)*(unitLoop θ)^((m-1)+n+1):=by
      rw [zpow_add₀ (unitLoop_ne θ),zpow_add₀ (unitLoop_ne θ),zpow_one]
      ring
    rw [E,show (m-1)+n+1=m+n by omega]
    unfold unitLoop
    rw [←Complex.exp_intCast_mul]
    congr 2
    ring
  unfold modeResidue angleResidue
  simp_rw [H,intervalIntegral.integral_const_mul]
  ring

theorem central_actual_mode(m n:ℤ)(A B:M2):
    central m n A B=modeResidue m n*traceForm A B:=by
  rw [mode_residue_eq,measured_residue]
  unfold central
  split <;>simp

#print axioms central_actual_mode
end AdS5CFT4.Perturbative.Narain
