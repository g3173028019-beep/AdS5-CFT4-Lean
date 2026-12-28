import Mathlib
/-! The unrefined U(N) Schur grand theta modes of Bourdier--
Drukker--Felix 1507.08659 Eq.(12,14) are genuine Laurent traces,
equivalently Chebyshev polynomials at half the fugacity. We
derive their coefficient mechanism directly from the polynomial
recurrence, not the proposed all-order large-N result.
The physical localization/Cauchy and grand theta product
identity are separately retained inputs. -/
noncomputable section
open Polynomial Real
namespace AdS5CFT4.Localization.SchurGrand

def U:ℕ→ℝ[X]
  | 0=>1
  | 1=>X
  | n+2=>X*U (n+1)-U n

@[simp] theorem U0:U 0=1:=rfl
@[simp] theorem U1:U 1=X:=rfl
theorem U_step(n:ℕ):U (n+2)=X*U (n+1)-U n:=rfl

theorem U_bound(n j:ℕ)(J:n<j): (U n).coeff j=0:=by
  induction n using Nat.twoStepInduction generalizing j with
  | zero=>simp [coeff_one,show j≠0 by omega]
  | one=>simp [coeff_X,show j≠1 by omega]
  | more n h₁ h₂=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [U_step,coeff_sub,coeff_X_mul]
    rw [h₂ k (by omega),h₁ (k+1) (by omega),sub_zero]

theorem U_top(n:ℕ):(U n).coeff n=1:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp
  | one=>simp
  | more n _ h₂=>
    rw [U_step,coeff_sub,show n+2=(n+1)+1 by omega,coeff_X_mul,h₂]
    rw [U_bound n (n+2) (by omega),sub_zero]

theorem U_even_const(k:ℕ):(U (2*k)).coeff 0=(-1:ℝ)^k:=by
  induction k with
  | zero=>simp
  | succ k IH=>
    rw [show 2*(k+1)=2*k+2 by omega,U_step,coeff_sub,coeff_X_mul_zero,zero_sub,IH,pow_succ]
    ring

theorem U_odd_const(k:ℕ):(U (2*k+1)).coeff 0=0:=by
  induction k with
  | zero=>simp
  | succ k IH=>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,U_step,coeff_sub,coeff_X_mul_zero,zero_sub,IH,neg_zero]

theorem U_even(k N:ℕ):
    (U (N+2*k)).coeff N=(-1:ℝ)^k*((N+k).choose k:ℝ):=by
  induction k generalizing N with
  | zero=>simp [U_top]
  | succ k IH=>
    induction N with
    | zero=>simpa using U_even_const (k+1)
    | succ N JH=>
      rw [show (N+1+2*(k+1))=(N+1+2*k)+2 by omega,U_step,coeff_sub,coeff_X_mul,
        show N+1+2*k+1=N+2*(k+1) by omega,JH,IH]
      rw [show (N+1+(k+1))=(N+k+1)+1 by omega,Nat.choose_succ_succ,
        Nat.cast_add,show N+(k+1)=N+k+1 by omega,show N+1+k=N+k+1 by omega,pow_succ]
      ring

theorem U_odd(k N:ℕ):(U (N+2*k+1)).coeff N=0:=by
  induction k generalizing N with
  | zero=>
    induction N with
    | zero=>simp
    | succ N JH=>
      rw [show N+1+2*0+1=N+2 by omega,U_step,coeff_sub,coeff_X_mul]
      rw [show N+2*0+1=N+1 by omega] at JH
      rw [JH,U_bound N (N+1) (by omega),sub_zero]
  | succ k IH=>
    induction N with
    | zero=>simpa using U_odd_const (k+1)
    | succ N JH=>
      rw [show N+1+2*(k+1)+1=(N+1+2*k+1)+2 by omega,U_step,coeff_sub,coeff_X_mul,
        show N+1+2*k+1+1=N+2*(k+1)+1 by omega,JH,IH,sub_zero]

def P:ℕ→ℝ[X]
  | 0=>2
  | 1=>X
  | n+2=>U (n+2)-U n

theorem P_step(n:ℕ):P (n+2)=X*P (n+1)-P n:=by
  cases n with
  | zero=>simp [P,U_step];ring
  | succ n=>cases n with
    | zero=>simp [P,U_step];ring
    | succ n=>
      simp only [P]
      rw [U_step (n+2),U_step n]
      ring

theorem P_cos(φ:ℝ)(n:ℕ):(P n).eval (2*cos φ)=2*cos ((n:ℝ)*φ):=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [P]
  | one=>simp [P]
  | more n h₁ h₂=>
    rw [P_step,eval_sub,eval_mul,eval_X,h₁,h₂]
    push_cast
    have A:=Real.cos_add ((n:ℝ)*φ+φ) φ
    have B:=Real.cos_sub ((n:ℝ)*φ+φ) φ
    rw [show ((n:ℝ)+1)*φ=(n:ℝ)*φ+φ by ring,
      show ((n:ℝ)+2)*φ=(n:ℝ)*φ+φ+φ by ring]
    rw [A,show (n:ℝ)*φ=(n:ℝ)*φ+φ-φ by ring,B]
    ring

theorem P_even(N n:ℕ)(NN:0<N):
    (P (N+2*n)).coeff N=(-1:ℝ)^n*(((N+n).choose n:ℝ)+((N+n-1).choose (n-1):ℝ)*(if n=0 then 0 else 1)):=by
  cases n with
  | zero=>
    cases N with
    | zero=>omega
    | succ N=>cases N with
      | zero=>norm_num [P]
      | succ N=>
        simp only [mul_zero,add_zero,P,coeff_sub,U_top,U_bound N (N+2) (by omega)]
        norm_num
  | succ n=>
    rw [show N+2*(n+1)=N+2*n+2 by omega,P,coeff_sub,
      show N+2*n+2=N+2*(n+1) by omega,U_even,U_even,pow_succ]
    simp only [show N+(n+1)-1=N+n by omega,Nat.add_sub_cancel,Nat.succ_ne_zero,if_false,mul_one]
    ring

#print axioms P_cos
#print axioms U_even
#print axioms U_odd
#print axioms P_even
end AdS5CFT4.Localization.SchurGrand
