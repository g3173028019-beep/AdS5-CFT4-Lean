import AdS5CFT4.Localization.WallRadialChargePhases
import Mathlib.Data.Nat.Choose.Basic

/-! Independent coefficient closure for the genuine measured monic
Laguerre recurrence. This is useful for the general S-wall phase
identity, rather than guessing its first few degrees. -/
noncomputable section
open Polynomial Finset
namespace AdS5CFT4.Localization.WallRadial
open TTStarLaguerreTower TTStarRadialMeasure

lemma rising_head (a:ℝ) (k:ℕ) : rising a (k+1)=a*rising (a+1) k := by
  unfold rising
  rw [prod_range_succ']
  simp only [Nat.cast_zero,add_zero]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl;intro j _
  push_cast
  ring

lemma rising_concat (a:ℝ) (k l:ℕ) : rising a (k+l)=rising a k*rising (a+k) l := by
  induction l with
  | zero => simp [rising]
  | succ l ih =>
    rw [show k+(l+1)=k+l+1 by omega,rising_succ,ih,rising_succ]
    push_cast
    ring

def coeffClosed (a:ℝ) (k j:ℕ) : ℝ :=
  (-1:ℝ)^(k-j)*(k.choose j:ℝ)*rising (a+j) (k-j)

theorem P_coeff_zero (a:ℝ) (k:ℕ) : (P a k).coeff 0=coeffClosed a k 0 := by
  induction k with
  | zero=>simp [P,coeffClosed,rising]
  | succ k ih=>
    rw [P,coeff_sub,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_X_mul_zero,ih]
    simp only [coeffClosed,Nat.choose_zero_right,Nat.sub_zero,Nat.cast_one,mul_one,Nat.cast_zero,add_zero]
    rw [rising_succ,pow_succ]
    ring

theorem P_coeff_stair (a:ℝ) (k j:ℕ) :
    (P a (k+1)).coeff (j+1)=(P a k).coeff j-(a+k+j+1)*(P a k).coeff (j+1) := by
  rw [P,coeff_sub,coeff_sub,coeff_X_mul,coeff_X_mul,coeff_C_mul,coeff_derivative]
  ring

theorem P_coeff_all (a:ℝ) (k j:ℕ) : (P a k).coeff j=coeffClosed a k j := by
  induction k generalizing j with
  | zero =>
    by_cases H:j=0
    · subst j;exact P_coeff_zero a 0
    · simp [P,coeffClosed,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero H),coeff_one,H]
  | succ k ih =>
    cases j with
    | zero=>exact P_coeff_zero a (k+1)
    | succ j=>
      rw [P_coeff_stair,ih j,ih (j+1)]
      by_cases H:j<k
      · let h:=k-(j+1)
        have X:k-j=h+1:=by dsimp [h];omega
        have Y:k+1-(j+1)=h+1:=by dsimp [h];omega
        have R:(j:ℝ)+1+(h:ℝ)=k:=by
          have E:j+1+h=k:=by dsimp [h];omega
          exact_mod_cast E
        have Q:((k.choose (j+1):ℝ)*((j:ℝ)+1))=(k.choose j:ℝ)*((k:ℝ)-j):=by
          have T : ((k.choose (j+1):ℝ)*((j+1:ℕ):ℝ))=(k.choose j:ℝ)*((k-j:ℕ):ℝ):=by
            exact_mod_cast (Nat.choose_succ_right_eq k j)
          rw [Nat.cast_sub (by omega:j≤k),Nat.cast_add,Nat.cast_one] at T
          exact T
        unfold coeffClosed
        rw [X,Y,show k-(j+1)=h by rfl,rising_head (a+j) h,rising_succ (a+(j+1:ℕ)) h,
          Nat.choose_succ_succ,pow_succ]
        push_cast
        rw [←add_assoc a (j:ℝ) 1,show a+(j:ℝ)+1+h=a+k by linarith only [R]]
        linear_combination -((-1:ℝ)^h*rising (a+(j:ℝ)+1) h)*Q
      · by_cases E:j=k
        · subst j;simp [coeffClosed,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),rising]
        · have K:k<j:=by omega
          simp [coeffClosed,Nat.choose_eq_zero_of_lt K,Nat.choose_eq_zero_of_lt (show k<j+1 by omega),
            Nat.choose_eq_zero_of_lt (show k+1<j+1 by omega)]

#print axioms P_coeff_all
end AdS5CFT4.Localization.WallRadial
