import AdS5CFT4.Localization.RankJumpMPCharacterJets
import AdS5CFT4.Localization.RankJumpMPFourierDerivative
/-! The monic polynomial insertion's entire real-frequency
Fourier transform follows inductively from the actual first
frequency derivative and the independently evaluated Gamma pair,
using both raising and lowering terms, not assumed orthogonality. -/
noncomputable section
open Complex Polynomial
namespace AdS5CFT4.Localization.RankJumpMP

def coef(d:ℕ):ℕ → ℝ
  | 0=>1
  | n+1=>coef d n*((d:ℝ)+n)/2

def closed(odd:Bool)(m n:ℕ)(s:ℝ):ℂ:=
  I^n*(coef (exponent odd m) n:ℂ)*(shape odd m n s:ℂ)

theorem closed_zero(odd:Bool)(m:ℕ)(s:ℝ):
    closed odd m 0 s=transform odd m s:=by
  rw [original_characteristic]
  simp [closed,coef,shape]

theorem closed_zeroDerivative(odd:Bool)(m:ℕ)(s:ℝ):
    HasDerivAt (closed odd m 0) (I*closed odd m 1 s) s:=by
  have H:closed odd m 0=(fun x:ℝ=>(shape odd m 0 x:ℂ)):=by ext x;simp [closed,coef]
  rw [H]
  convert (shape_zeroJet odd m s).ofReal_comp using 1
  unfold closed coef
  push_cast
  ring_nf
  simp [coef,I_sq] <;> ring

theorem closed_succDerivative(odd:Bool)(m n:ℕ)(s:ℝ):
    HasDerivAt (closed odd m (n+1))
      (I*(closed odd m (n+2) s+(beta (exponent odd m) (n+1):ℂ)*closed odd m n s)) s:=by
  have H:=((shape_succJet odd m n s).ofReal_comp).const_mul (I^(n+1)*(coef (exponent odd m) (n+1):ℂ))
  convert H using 1
  · rfl
  · simp only [closed,coef,beta,Nat.cast_add,Nat.cast_one]
    push_cast
    rw [show I^(n+2)=I^n*I*I by rw [pow_succ,pow_succ],pow_succ I n]
    ring_nf
    simp [I_sq] <;> ring

theorem actual_polynomial_character(odd:Bool)(m n:ℕ)(s:ℝ):
    polyTransform odd m (P (exponent odd m) n) s=closed odd m n s:=by
  induction n using Nat.twoStepInduction generalizing s with
  | zero=>rw [P,transform_one,closed_zero]
  | one=>
    have H:=measured_derivative odd m (1:ℝ[X]) s
    have E:polyTransform odd m (1:ℝ[X])=closed odd m 0:=by
      funext t
      rw [transform_one,closed_zero]
    rw [E,mul_one] at H
    have A:=H.unique (closed_zeroDerivative odd m s)
    exact mul_left_cancel₀ I_ne_zero A
  | more n A B=>
    have H:=measured_derivative odd m (P (exponent odd m) (n+1)) s
    have E:polyTransform odd m (P (exponent odd m) (n+1))=closed odd m (n+1):=by
      funext t
      -- The induction must hold at all frequencies, not just a selected point.
      exact B t
    rw [E] at H
    have D:=mul_left_cancel₀ I_ne_zero (H.unique (closed_succDerivative odd m n s))
    rw [P,transform_sub,transform_scale,D,A s]
    ring

theorem measured_zero(odd:Bool)(m:ℕ):
    measured odd m (P (exponent odd m) 0)=mass odd m:=by
  have H:=actual_polynomial_character odd m 0 0
  rw [transform_at_zero] at H
  simp [closed,coef,shape_zero] at H
  exact_mod_cast H

theorem measured_positive_index(odd:Bool)(m n:ℕ):
    measured odd m (P (exponent odd m) (n+1))=0:=by
  have H:=actual_polynomial_character odd m (n+1) 0
  rw [transform_at_zero] at H
  simp [closed,shape_posIndex_zero] at H
  exact_mod_cast H

#print axioms actual_polynomial_character
#print axioms measured_positive_index
end AdS5CFT4.Localization.RankJumpMP
