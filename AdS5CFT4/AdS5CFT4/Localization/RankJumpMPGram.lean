import AdS5CFT4.Localization.RankJumpMPCharacter
/-! Actual real weighted Gram, obtained from the verified
mean-zero modes and their exact three-term recurrence. -/
noncomputable section
open Polynomial Finset MeasureTheory
namespace AdS5CFT4.Localization.RankJumpMP

theorem measured_sum{ι:Type*}(s:Finset ι)(odd:Bool)(m:ℕ)(f:ι → ℝ[X]):
    measured odd m (∑i∈s,f i)=∑i∈s,measured odd m (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [measured]
  | insert a s H IH=>rw [sum_insert H,measured_add,sum_insert H,IH]

theorem lower_power_zero(odd:Bool)(m j n:ℕ)(H:j < n):
    measured odd m (X^j*P (exponent odd m) n)=0:=by
  induction j generalizing n with
  | zero=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0)
    simp [measured_positive_index]
  | succ j IH=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0)
    have E:X^(j+1)*P (exponent odd m) (k+1)=
        X^j*P (exponent odd m) (k+2)+C (beta (exponent odd m) (k+1))*(X^j*P (exponent odd m) k):=by
      calc
        _=X^j*(X*P (exponent odd m) (k+1)):=by rw [pow_succ];ring
        _=_:=by rw [recurrence_mul];ring
    rw [E,measured_add,measured_scale,IH (k+2) (by omega),IH k (by omega)]
    ring

theorem lower_poly_zero(odd:Bool)(m n:ℕ)(p:ℝ[X])(H:p.natDegree < n):
    measured odd m (p*P (exponent odd m) n)=0:=by
  classical
  have E:p*P (exponent odd m) n=∑j∈p.support,C (p.coeff j)*(X^j*P (exponent odd m) n):=by
    conv_lhs=>rw [←sum_C_mul_X_pow_eq p,Polynomial.sum,sum_mul]
    apply sum_congr rfl
    intro j J
    ring
  rw [E,measured_sum]
  apply sum_eq_zero
  intro j J
  rw [measured_scale,lower_power_zero odd m j n (lt_of_le_of_lt (le_natDegree_of_ne_zero (mem_support_iff.mp J)) H),mul_zero]

theorem gram_zero(odd:Bool)(m i j:ℕ)(H:i ≠ j):
    measured odd m (P (exponent odd m) i*P (exponent odd m) j)=0:=by
  rcases lt_or_gt_of_ne H with H|H
  · apply lower_poly_zero
    rw [degree];exact H
  · rw [mul_comm]
    apply lower_poly_zero
    rw [degree];exact H

def norm(odd:Bool)(m n:ℕ):ℝ:=mass odd m*∏j∈range n,beta (exponent odd m) (j+1)

theorem norm_step(odd:Bool)(m n:ℕ):
    norm odd m (n+1)=beta (exponent odd m) (n+1)*norm odd m n:=by
  unfold norm
  rw [prod_range_succ]
  ring

theorem gram_norm(odd:Bool)(m n:ℕ):
    measured odd m (P (exponent odd m) n*P (exponent odd m) n)=norm odd m n:=by
  induction n with
  | zero=>simp [P,norm,show measured odd m (1:ℝ[X])=mass odd m by simpa [P] using measured_zero odd m]
  | succ n IH=>
    rw [norm_step,←IH]
    have E:P (exponent odd m) (n+1)*P (exponent odd m) (n+1)=
      (X*P (exponent odd m) n)*P (exponent odd m) (n+1)-
      C (if n=0 then 0 else beta (exponent odd m) n) *
        (P (exponent odd m) (n-1)*P (exponent odd m) (n+1)):=by
      cases n with
      | zero=>simp [P]
      | succ k=>simp only [P,show k+1 ≠ 0 by omega,if_false,Nat.add_sub_cancel];ring
    rw [E,measured_sub,measured_scale,gram_zero odd m (n-1) (n+1) (by omega),mul_zero,sub_zero]
    have F:(X*P (exponent odd m) n)*P (exponent odd m) (n+1)=
      P (exponent odd m) n*(X*P (exponent odd m) (n+1)):=by ring
    rw [F,recurrence_mul,mul_add,measured_add,gram_zero odd m n (n+2) (by omega),zero_add]
    rw [show P (exponent odd m) n*(C (beta (exponent odd m) (n+1))*P (exponent odd m) n)=
      C (beta (exponent odd m) (n+1))*(P (exponent odd m) n*P (exponent odd m) n) by ring,measured_scale]

theorem norm_pos(odd:Bool)(m n:ℕ):0<norm odd m n:=by
  have E:0<exponent odd m:=by cases odd <;>simp [exponent] <;>omega
  unfold norm mass
  apply mul_pos (div_pos (Real.Gamma_pos_of_pos (by exact_mod_cast E)) (by positivity))
  apply prod_pos
  intro j J
  unfold beta
  have H:(1:ℝ) ≤ exponent odd m:=by exact_mod_cast E
  have J0:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
  have K:(0:ℝ)<(exponent odd m:ℝ)+(j+1:ℕ)-1:=by linarith
  exact div_pos (mul_pos J0 K) (by norm_num)

theorem gram_exact(odd:Bool)(m i j:ℕ):
    measured odd m (P (exponent odd m) i*P (exponent odd m) j)=if i=j then norm odd m i else 0:=by
  by_cases H:i=j
  · subst j;simp [gram_norm]
  · simp [H,gram_zero odd m i j H]

#print axioms lower_poly_zero
#print axioms gram_exact
end AdS5CFT4.Localization.RankJumpMP
