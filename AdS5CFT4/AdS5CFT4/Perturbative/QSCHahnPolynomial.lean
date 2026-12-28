import AdS5CFT4.Perturbative.QSCHahnBasis
import AdS5CFT4.Perturbative.TwistThreeWilsonCoefficients
import Mathlib.Algebra.Polynomial.Monic
/-! # Actual terminated continuous-Hahn QSC leading polynomial
The coefficient ratio is exactly that of _3F_2(−S,S+1,x;1,1;1).
The independent previous signed-binomial recurrence is reused only
as a finite combinatorial theorem, not as length-three dynamics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Polynomial

def coefficient(S:ℕ):ℕ→ℂ
  | 0=>1
  | n+1=>coefficient S n*((n:ℂ)-S)*((n:ℂ)+S+1)/((n:ℂ)+1)^3
theorem recurrence(S n:ℕ):coefficient S (n+1)*((n:ℂ)+1)^3=
    coefficient S n*((n:ℂ)-S)*((n:ℂ)+S+1):=by
  have N:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  simp [coefficient,N]
theorem weighted(S n:ℕ)(N:n≤S):coefficient S n*(n.factorial:ℂ)=TwistThreeWilson.signedBin S n:=by
  induction n with
  | zero=>simp [coefficient,TwistThreeWilson.signedBin]
  | succ n ih=>
    have nz:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    calc
      _=coefficient S (n+1)*((n:ℂ)+1)^3*(n.factorial:ℂ):=by
        simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ];ring
      _=TwistThreeWilson.signedBin S n*((n:ℂ)-S)*((n:ℂ)+S+1):=by
        rw [recurrence,show (coefficient S n*((n:ℂ)-S)*((n:ℂ)+S+1))*(n.factorial:ℂ)=
          (coefficient S n*(n.factorial:ℂ))*((n:ℂ)-S)*((n:ℂ)+S+1) by ring,ih (by omega)]
      _=_:=(TwistThreeWilson.signed_recurrence S n (by omega)).symm

def partialF(S K:ℕ)(x:ℂ):ℂ:=∑ n∈range (K+1),coefficient S n*rising n x
def f(S:ℕ):ℂ→ℂ:=partialF S S
def q(S:ℕ)(u:ℂ):ℂ:=f S (rapidity u)

theorem partial_succ(S K:ℕ)(x:ℂ):partialF S (K+1) x=partialF S K x+coefficient S (K+1)*rising (K+1) x:=by
  simp [partialF,sum_range_succ]

theorem Dpartial(S K:ℕ)(x:ℂ):D (partialF S K) x-(S:ℂ)*(S+1:ℂ)*partialF S K x=
    ((K:ℂ)*(K+1:ℂ)-(S:ℂ)*(S+1:ℂ))*coefficient S K*rising K x:=by
  induction K with
  | zero=>simp [partialF,coefficient,Dzero,rising,D] <;>ring
  | succ K ih=>
    have E:partialF S (K+1)=(fun x=>partialF S K x+coefficient S (K+1)*rising (K+1) x):=funext (partial_succ S K)
    rw [E,Dadd,Dscale,Dbasis]
    push_cast
    linear_combination ih-rising K x*recurrence S K

theorem eigen(S:ℕ)(x:ℂ):D (f S) x=(S:ℂ)*(S+1:ℂ)*f S x:=by
  apply sub_eq_zero.mp
  simpa [f] using Dpartial S S x

theorem actual_baxter(S:ℕ)(u:ℂ):
    (u+I/2)^2*q S (u+I)+(u-I/2)^2*q S (u-I)=
      (2*u^2-(S:ℂ)*(S+1:ℂ)-1/2)*q S u:=by
  have H:=physical_D (f S) u
  rw [eigen] at H
  change (u+I/2)^2*(q S (u+I)-q S u)+(u-I/2)^2*(q S (u-I)-q S u)=
    -((S:ℂ)*(S+1:ℂ)*q S u) at H
  ring_nf at H ⊢
  simp only [I_sq] at H ⊢
  linear_combination H

def risingPoly:ℕ→Polynomial ℂ
  | 0=>1
  | n+1=>risingPoly n*(X+C (n:ℂ))

theorem rising_eval(n:ℕ)(x:ℂ):(risingPoly n).eval x=rising n x:=by
  induction n with
  | zero=>simp [risingPoly,rising]
  | succ n ih=>simp [risingPoly,rising_succ,ih]

def fPoly(S:ℕ):Polynomial ℂ:=∑ n∈range (S+1),C (coefficient S n)*risingPoly n
theorem f_eval(S:ℕ)(x:ℂ):(fPoly S).eval x=f S x:=by
  simp [fPoly,f,partialF,Polynomial.eval_finsetSum,rising_eval]

theorem rising_monic_degree(n:ℕ):(risingPoly n).Monic∧(risingPoly n).natDegree=n:=by
  induction n with
  | zero=>simp [risingPoly]
  | succ n ih=>
    have M:(X+C (n:ℂ):Polynomial ℂ).Monic:=monic_X_add_C _
    rw [risingPoly]
    exact ⟨ih.1.mul M,by rw [ih.1.natDegree_mul M,ih.2,natDegree_X_add_C]⟩

theorem top_ne(S:ℕ):coefficient S S≠0:=by
  intro H
  have C:=weighted S S le_rfl
  rw [H,zero_mul,TwistThreeWilson.signedBin,Nat.choose_self,Nat.cast_one,mul_one] at C
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0))
    (by exact_mod_cast Nat.choose_ne_zero (show S≤S+S by omega))) C.symm

theorem degree(S:ℕ):(fPoly S).natDegree=S:=by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold fPoly
    apply natDegree_sum_le_of_forall_le
    intro k hk
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(rising_monic_degree k).2]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  · rw [fPoly,Polynomial.finsetSum_coeff,Finset.sum_eq_single S]
    · have H:=(rising_monic_degree S).1.coeff_natDegree
      rw [(rising_monic_degree S).2] at H
      rw [coeff_C_mul,H,mul_one]
      exact top_ne S
    · intro k hk ne
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [(rising_monic_degree k).2];have :=mem_range.mp hk;omega),mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr (by omega)))

theorem rising_zero(n:ℕ):rising (n+1) 0=0:=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>rw [rising_succ,ih,zero_mul]
theorem rising_one(n:ℕ):rising n 1=(n.factorial:ℂ):=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>rw [rising_succ,ih,Nat.factorial_succ];push_cast;ring
theorem f_zero(S:ℕ):f S 0=1:=by
  unfold f partialF
  rw [sum_range_succ']
  simp only [rising_zero,mul_zero,sum_const_zero,zero_add]
  simp [rising,coefficient]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_baxter
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.degree
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.weighted
