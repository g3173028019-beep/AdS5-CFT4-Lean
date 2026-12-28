import AdS5CFT4.Perturbative.QSCHahnReciprocalPoly

/-! The measured reciprocal QSC polynomial has no odd
coefficients to order three, and its actual quadratic
and quartic coefficient updates are fixed by the
positive Jacobi recurrence. These are arbitrary-spin
finite identities, not fit to low-spin values. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset
open scoped BigOperators

theorem flip_coeff_step(n k:ℕ):
    (flipHahn (n+2)).coeff (k+2)=(flipHahn (n+1)).coeff (k+2)-
      (jacBeta n:ℂ)*(flipHahn n).coeff k:=by
  rw [show flipHahn (n+2)=flipHahn (n+1)-C (jacBeta n:ℂ)*X^2*flipHahn n by rfl]
  rw [coeff_sub,mul_assoc,coeff_C_mul,pow_two,mul_assoc,coeff_X_mul,coeff_X_mul]

theorem flip_coeff0_step(n:ℕ):(flipHahn (n+2)).coeff 0=(flipHahn (n+1)).coeff 0:=by
  rw [show flipHahn (n+2)=flipHahn (n+1)-C (jacBeta n:ℂ)*X^2*flipHahn n by rfl]
  rw [coeff_sub,mul_assoc,coeff_C_mul,pow_two,mul_assoc,coeff_X_mul_zero,mul_zero,sub_zero]

theorem flip_coeff1_step(n:ℕ):(flipHahn (n+2)).coeff 1=(flipHahn (n+1)).coeff 1:=by
  rw [show flipHahn (n+2)=flipHahn (n+1)-C (jacBeta n:ℂ)*X^2*flipHahn n by rfl]
  rw [coeff_sub,mul_assoc,coeff_C_mul,pow_two,mul_assoc,show (1:ℕ)=0+1 by rfl,coeff_X_mul,coeff_X_mul_zero,mul_zero,sub_zero]

def lowGood(n:ℕ):Prop:=(flipHahn n).coeff 0=1 ∧ (flipHahn n).coeff 1=0 ∧ (flipHahn n).coeff 3=0

theorem flip_low_pair(n:ℕ):lowGood n ∧ lowGood (n+1):=by
  induction n with
  | zero=>norm_num [lowGood,flipHahn,Polynomial.coeff_one]
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    rcases ih.1 with ⟨A₀,A₁,A₃⟩
    rcases ih.2 with ⟨B₀,B₁,B₃⟩
    refine ⟨?_,?_,?_⟩
    · rw [flip_coeff0_step,B₀]
    · rw [flip_coeff1_step,B₁]
    · have K:=flip_coeff_step n 1
      change (flipHahn (n+2)).coeff 3=(flipHahn (n+1)).coeff 3-(jacBeta n:ℂ)*(flipHahn n).coeff 1 at K
      rw [K,B₃,A₁,mul_zero,sub_zero]

theorem flip_coeff0(n:ℕ):(flipHahn n).coeff 0=1:=(flip_low_pair n).1.1
theorem flip_coeff1(n:ℕ):(flipHahn n).coeff 1=0:=(flip_low_pair n).1.2.1
theorem flip_coeff3(n:ℕ):(flipHahn n).coeff 3=0:=(flip_low_pair n).1.2.2

def betaPrefix(n:ℕ):ℝ:=∑j∈range (n-1),jacBeta j
theorem betaPrefix_step(n:ℕ):betaPrefix (n+2)=betaPrefix (n+1)+jacBeta n:=by
  unfold betaPrefix
  simp [Finset.sum_range_succ]

theorem flip_coeff2_pair(n:ℕ):
    (flipHahn n).coeff 2= -(betaPrefix n:ℂ) ∧
    (flipHahn (n+1)).coeff 2= -(betaPrefix (n+1):ℂ):=by
  induction n with
  | zero=>norm_num [flipHahn,betaPrefix,Polynomial.coeff_one]
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    have K:=flip_coeff_step n 0
    change (flipHahn (n+2)).coeff 2=(flipHahn (n+1)).coeff 2-(jacBeta n:ℂ)*(flipHahn n).coeff 0 at K
    rw [K,ih.2,flip_coeff0,betaPrefix_step,Complex.ofReal_add]
    ring

theorem flip_coeff2(n:ℕ):(flipHahn n).coeff 2= -(betaPrefix n:ℂ):=(flip_coeff2_pair n).1

#print axioms flip_coeff2
#print axioms flip_low_pair
end AdS5CFT4.Perturbative.QSC.Hahn
