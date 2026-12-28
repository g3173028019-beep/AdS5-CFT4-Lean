import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! Exact finite elementary symmetric coefficient and collision
bounds from the literal Bernoulli product. No asymptotic
independence assumption is used. -/
open Finset Polynomial
noncomputable section
namespace AdS5CFT4.Localization.ExteriorDilute
variable {ι:Type*} [DecidableEq ι]

def poly(s:Finset ι)(w:ι → ℝ):ℝ[X]:=∏i∈s,(1+C (w i)*X)
def elem(s:Finset ι)(w:ι → ℝ)(k:ℕ):ℝ:=(poly s w).coeff k
def total(s:Finset ι)(w:ι → ℝ):ℝ:=∑i∈s,w i
def second(s:Finset ι)(w:ι → ℝ):ℝ:=∑i∈s,w i^2

lemma poly_erase(s:Finset ι)(w:ι → ℝ){i:ι}(I:i∈s):
    poly s w=(1+C (w i)*X)*poly (s.erase i) w:=by
  unfold poly
  exact (Finset.mul_prod_erase s (fun i=>1+C (w i)*X) I).symm

lemma elem_zero(s:Finset ι)(w:ι → ℝ):elem s w 0=1:=by
  unfold elem poly
  simp [coeff_zero_prod]

lemma elem_erase(s:Finset ι)(w:ι → ℝ){i:ι}(I:i∈s)(k:ℕ):
    elem s w (k+1)=elem (s.erase i) w (k+1)+w i*elem (s.erase i) w k:=by
  unfold elem
  rw [poly_erase s w I,add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul]

lemma elem_nonneg(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0 ≤ w i)(k:ℕ):0≤elem s w k:=by
  induction s using Finset.induction_on generalizing k with
  | empty=>simp [elem,poly,coeff_one];split <;> norm_num
  | insert i s I IH=>
    cases k with
    | zero=>rw [elem_zero];norm_num
    | succ k=>
      rw [elem_erase (insert i s) w (mem_insert_self _ _) k,erase_insert I]
      have H:∀j∈s,0≤w j:=fun j J=>W j (mem_insert_of_mem J)
      exact add_nonneg (IH H (k+1)) (mul_nonneg (W i (mem_insert_self _ _)) (IH H k))

lemma erase_le(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0 ≤ w i){i:ι}(I:i∈s)(k:ℕ):
    elem (s.erase i) w k≤elem s w k:=by
  cases k with
  | zero=>rw [elem_zero,elem_zero]
  | succ k=>
    rw [elem_erase s w I]
    exact le_add_of_nonneg_right (mul_nonneg (W i I) (elem_nonneg _ _ (fun j J=>W j (mem_of_mem_erase J)) _))

theorem marked_recurrence(s:Finset ι)(w:ι → ℝ)(k:ℕ):
    ((k:ℝ)+1)*elem s w (k+1)=∑i∈s,w i*elem (s.erase i) w k:=by
  have H:((poly s w).derivative).coeff k=
      (∑i∈s,poly (s.erase i) w*(1+C (w i)*X).derivative).coeff k:=
    congrArg (fun p:ℝ[X]=>p.coeff k) (derivative_prod_finset (s:=s) (f:=fun i=>1+C (w i)*X))
  simp only [coeff_derivative,derivative_add,derivative_one,derivative_mul,derivative_C,
    derivative_X,zero_mul,mul_one,zero_add,finsetSum_coeff,coeff_mul_C,Nat.cast_add,Nat.cast_one] at H
  change elem s w (k+1)*((k:ℝ)+1)=∑i∈s,elem (s.erase i) w k*w i at H
  rw [mul_comm, H]
  exact sum_congr rfl (fun i _=>mul_comm _ _)

theorem upper(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(k:ℕ):
    ((k:ℝ)+1)*elem s w (k+1) ≤ total s w*elem s w k:=by
  rw [marked_recurrence,total,sum_mul]
  exact sum_le_sum (fun i I=>mul_le_mul_of_nonneg_left (erase_le s w W I k) (W i I))

theorem lower(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(k:ℕ):
    total s w*elem s w (k+1)-second s w*elem s w k ≤ ((k:ℝ)+2)*elem s w (k+2):=by
  have H:=marked_recurrence s w (k+1)
  push_cast at H
  rw [show (k:ℝ)+1+1=(k:ℝ)+2 by ring] at H
  rw [H,total,second,sum_mul,sum_mul,←sum_sub_distrib]
  apply sum_le_sum
  intro i I
  rw [elem_erase s w I k]
  have E:=mul_le_mul_of_nonneg_left (erase_le s w W I k) (sq_nonneg (w i))
  nlinarith only [E]

#print axioms marked_recurrence
#print axioms upper
#print axioms lower
end AdS5CFT4.Localization.ExteriorDilute
