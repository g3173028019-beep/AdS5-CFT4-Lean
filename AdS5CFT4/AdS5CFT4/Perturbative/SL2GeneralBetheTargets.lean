import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # Physical filled Bethe-number baseline and its sharp pair bound.
For S labelled roots, the consecutive target π(i−(S−1)/2) is
exactly a sum of ordered signs. Thus its contraction with any array
is bounded by π/4 times the actual double absolute-difference sum,
even when the root array is not already ordered. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open Finset Real
def orderSign {n:ℕ}(i j:Fin n):ℝ:=if j < i then 1 else if i < j then -1 else 0
def baseTarget {n:ℕ}(i:Fin n):ℝ:=(π/2)*(∑j,orderSign i j)
def target {n:ℕ}(a:Fin n→ℝ)(i:Fin n):ℝ:=baseTarget i+π*a i
def absSum {n:ℕ}(r:Fin n→ℝ):ℝ:=∑i,|r i|
def pairAbs {n:ℕ}(r:Fin n→ℝ):ℝ:=∑i,∑j,|r i-r j|

theorem sign_anti {n:ℕ}(i j:Fin n):orderSign i j= -orderSign j i:=by
  rcases lt_trichotomy i j with H|rfl|H
  · simp [orderSign,H,not_lt.mpr H.le]
  · simp [orderSign]
  · simp [orderSign,H,not_lt.mpr H.le]

theorem sign_split {n:ℕ}(i j:Fin n):orderSign i j=(if j < i then 1 else 0)-(if i < j then 1 else 0):=by
  rcases lt_trichotomy i j with H|rfl|H
  · simp [orderSign,H,not_lt.mpr H.le]
  · simp [orderSign]
  · simp [orderSign,H,not_lt.mpr H.le]

theorem base_formula {n:ℕ}(i:Fin n):baseTarget i=π*((i.val:ℝ)-((n:ℝ)-1)/2):=by
  have A:(∑j:Fin n,if j < i then (1:ℝ) else 0)=(i.val:ℝ):=by
    rw [←sum_filter]
    have H:univ.filter (fun j:Fin n=>j < i)=Iio i:=by ext j;simp
    rw [H,sum_const,Fin.card_Iio,nsmul_eq_mul,mul_one]
  have B:(∑j:Fin n,if i < j then (1:ℝ) else 0)=((n:ℝ)-i.val-1):=by
    have I:=i.isLt
    rw [←sum_filter]
    have H:univ.filter (fun j:Fin n=>i < j)=Ioi i:=by ext j;simp
    rw [H,sum_const,Fin.card_Ioi,nsmul_eq_mul,mul_one]
    push_cast [Nat.cast_sub (by omega:1≤n),Nat.cast_sub (by omega:i.val≤n-1)]
    ring
  unfold baseTarget
  simp_rw [sign_split,sum_sub_distrib,A,B]
  ring

theorem base_contraction_bound {n:ℕ}(r:Fin n→ℝ):
    ∑i,baseTarget i*r i≤(π/4)*pairAbs r:=by
  have N:(∑i:Fin n,∑j:Fin n,orderSign i j*r j)= -(∑i:Fin n,∑j:Fin n,orderSign i j*r i):=by
    rw [sum_comm,←sum_neg_distrib]
    refine sum_congr rfl fun i _=>?_
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun j _=>?_
    rw [sign_anti j i,neg_mul]
  have E0:(∑i,baseTarget i*r i)=(π/2)*(∑i:Fin n,∑j:Fin n,orderSign i j*r i):=by
    rw [mul_sum]
    refine sum_congr rfl fun i _=>?_
    unfold baseTarget
    rw [←sum_mul]
    ring
  have E1:(∑i:Fin n,∑j:Fin n,orderSign i j*(r i-r j))=
      2*(∑i:Fin n,∑j:Fin n,orderSign i j*r i):=by
    simp only [mul_sub,sum_sub_distrib,N]
    ring
  have E:(∑i,baseTarget i*r i)=(π/4)*(∑i:Fin n,∑j:Fin n,orderSign i j*(r i-r j)):=by
    rw [E0,E1]
    ring
  rw [E]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pairAbs
  refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
  rcases lt_trichotomy i j with H|rfl|H
  · simpa [orderSign,H,not_lt.mpr H.le] using neg_le_abs (r i-r j)
  · simp [orderSign]
  · simpa [orderSign,H,not_lt.mpr H.le] using le_abs_self (r i-r j)

theorem pair_abs_bound {n:ℕ}(r:Fin n→ℝ):pairAbs r≤2*(n:ℝ)*absSum r:=by
  have H:pairAbs r≤∑i:Fin n,∑j:Fin n,(|r i|+|r j|):=
    sum_le_sum fun i _=>sum_le_sum fun j _=>by
      simpa [sub_eq_add_neg] using abs_add_le (r i) (-r j)
  have S:(∑i:Fin n,∑_j:Fin n,|r i|)=(n:ℝ)*absSum r:=by
    simp [sum_const,nsmul_eq_mul,←mul_sum,absSum]
  have T:(∑_i:Fin n,∑j:Fin n,|r j|)=(n:ℝ)*absSum r:=by rw [sum_comm,S]
  simp only [sum_add_distrib,S,T] at H
  linarith

theorem target_bound {n:ℕ}(L:ℕ)(a r:Fin n→ℝ)(δ:ℝ)(A:∀i,|a i|≤(L:ℝ)/2-δ):
    ∑i,target a i*r i≤(π/4)*pairAbs r+π*((L:ℝ)/2-δ)*absSum r:=by
  unfold target
  simp only [add_mul,sum_add_distrib]
  apply add_le_add (base_contraction_bound r)
  unfold absSum
  rw [mul_sum]
  refine sum_le_sum fun i _=>?_
  have H:a i*r i≤((L:ℝ)/2-δ)*|r i|:=by
    calc
      _≤ |a i*r i|:=le_abs_self _
      _= |a i| * |r i|:=abs_mul _ _
      _≤ _:=mul_le_mul_of_nonneg_right (A i) (abs_nonneg _)
  have E:=mul_le_mul_of_nonneg_left H pi_pos.le
  linarith

end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.base_formula
#print axioms AdS5CFT4.Perturbative.SL2.General.target_bound
