import AdS5CFT4.Localization.RankJumpUndampedMoments
/-! Monic Meixner–Pollaczek recurrence in the real rank-jump
Cartan variable. The coefficients and their true Gram will be
derived by the independent measured Fourier characteristic;
normalization is not assigned to the recurrence by definition. -/
noncomputable section
open Polynomial MeasureTheory Real Finset
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted

def beta(d n:ℕ):ℝ:=(n:ℝ)*((d:ℝ)+(n:ℝ)-1)/4

def P(d:ℕ):ℕ → ℝ[X]
  | 0=>1
  | 1=>X
  | n+2=>X*P d (n+1)-C (beta d (n+1))*P d n

theorem topCoeff(d n:ℕ):(P d n).coeff n=1∧∀j>n,(P d n).coeff j=0:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [P];intro j J;simp [coeff_one,show j ≠ 0 by omega,show 0 ≠ j by omega]
  | one=>
    constructor
    · simp [P]
    · intro j J;simp [P,coeff_X,show j ≠ 1 by omega]
  | more n IH JH=>
    constructor
    · rw [P,coeff_sub,coeff_X_mul,coeff_C_mul,JH.1,IH.2 _ (by omega)]
      simp
    · intro j J
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j ≠ 0)
      rw [P,coeff_sub,coeff_X_mul,coeff_C_mul,JH.2 k (by omega),IH.2 (k+1) (by omega)]
      simp

theorem degree(d n:ℕ):(P d n).natDegree=n:=by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (topCoeff d n).2
  · apply le_natDegree_of_ne_zero
    rw [(topCoeff d n).1]
    norm_num

theorem monic(d n:ℕ):(P d n).Monic:=by
  unfold Monic leadingCoeff
  rw [degree,(topCoeff d n).1]

theorem polynomial_I(odd:Bool)(m:ℕ)(p:ℝ[X]):
    Integrable (fun x:ℝ=>p.eval x*oneWeight odd m x):=by
  induction p using Polynomial.induction_on' with
  | add p q IH JH=>
    convert IH.add JH using 1
    ext x;simp [eval_add,add_mul]
  | monomial n a=>
    have H:Integrable (fun x:ℝ=>a*(x^n*oneWeight odd m x)):=(actual_one_moment_I odd m n).const_mul a
    simpa [eval_monomial,mul_assoc] using H

def measured(odd:Bool)(m:ℕ)(p:ℝ[X]):ℝ:=∫x:ℝ,p.eval x*oneWeight odd m x

theorem measured_add(odd:Bool)(m:ℕ)(p q:ℝ[X]):
    measured odd m (p+q)=measured odd m p+measured odd m q:=by
  unfold measured
  simp only [eval_add,add_mul]
  exact integral_add (polynomial_I odd m p) (polynomial_I odd m q)

theorem measured_scale(odd:Bool)(m:ℕ)(r:ℝ)(p:ℝ[X]):
    measured odd m (C r*p)=r*measured odd m p:=by
  unfold measured
  simp only [eval_mul,eval_C,mul_assoc,integral_const_mul]

theorem measured_sub(odd:Bool)(m:ℕ)(p q:ℝ[X]):
    measured odd m (p-q)=measured odd m p-measured odd m q:=by
  unfold measured
  simp only [eval_sub,sub_mul]
  exact integral_sub (polynomial_I odd m p) (polynomial_I odd m q)

theorem recurrence_mul(d n:ℕ):
    X*P d (n+1)=P d (n+2)+C (beta d (n+1))*P d n:=by rw [P];ring

#print axioms monic
#print axioms polynomial_I
end AdS5CFT4.Localization.RankJumpMP
