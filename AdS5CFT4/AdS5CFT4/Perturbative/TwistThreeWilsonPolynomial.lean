import AdS5CFT4.Perturbative.TwistThreeWilsonBasis
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Construct the true terminated all-even-spin Baxter polynomial
For physical Lorentz spin S=2M use elementary recurrence in the Wilson
basis. A telescoping partialQ-sum identity proves the exact difference
equation; the normalization at ±i/2 is independently nonzero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Complex Finset Polynomial
set_option linter.unusedSimpArgs false

def coefficient (M : ℕ) : ℕ→ℂ
  | 0=>1
  | n+1=>coefficient M n*((n:ℂ)-M)*((n:ℂ)+M+1)/((n:ℂ)+1)^4

theorem recurrence (M n : ℕ) :
    coefficient M (n+1)*((n:ℂ)+1)^4 =
      coefficient M n*((n:ℂ)-M)*((n:ℂ)+M+1) := by
  have hn:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  simp [coefficient,hn]

def partialQ (M K : ℕ) (u : ℂ) := ∑ n∈range (K+1),coefficient M n*basis n u
def Q (M:ℕ) := partialQ M M

theorem partial_succ (M K : ℕ) (u : ℂ) :
    partialQ M (K+1) u=partialQ M K u+coefficient M (K+1)*basis (K+1) u:=by
  simp [partialQ,Finset.sum_range_succ]

theorem Bpartial (M K : ℕ) (u : ℂ) :
    B (partialQ M K) u+4*(M:ℂ)*((M:ℂ)+1)*u*partialQ M K u =
      4*u*((M:ℂ)*((M:ℂ)+1)-(K:ℂ)*((K:ℂ)+1))*coefficient M K*basis K u := by
  induction K with
  | zero=>simp [partialQ,coefficient,Bzero,basis,B];ring
  | succ K ih =>
      have E : partialQ M (K+1)=(fun x=>partialQ M K x+coefficient M (K+1)*basis (K+1) x):=funext (partial_succ M K)
      rw [E,Badd,Bscale,Bbasis]
      push_cast
      linear_combination ih+4*u*basis K u*(recurrence M K)

theorem baxter (M : ℕ) (u : ℂ) :
    (u+I/2)^3*Q M (u+I)+(u-I/2)^3*Q M (u-I) =
      (2*u^3-(4*(M:ℂ)*((M:ℂ)+1)+3/2)*u)*Q M u := by
  have H:=Bpartial M M u
  simp only [sub_self,mul_zero,zero_mul] at H
  change B (Q M) u+4*(M:ℂ)*((M:ℂ)+1)*u*Q M u=0 at H
  unfold B at H
  ring_nf at H ⊢
  simp only [Complex.I_sq] at H ⊢
  have I3 : I^3= -I:=by rw [pow_succ,Complex.I_sq];ring
  simp only [I3] at H ⊢
  linear_combination H

def basisPoly : ℕ→Polynomial ℂ
  | 0=>1
  | n+1=>basisPoly n*(X^2+C (((n:ℂ)+1/2)^2))
theorem basis_eval (n:ℕ) (u:ℂ) : (basisPoly n).eval u=basis n u := by
  induction n with
  | zero=>simp [basisPoly,basis]
  | succ n ih=>simp [basisPoly,basis_succ,ih]

def Qpoly (M:ℕ) : Polynomial ℂ :=
  ∑ n∈range (M+1),C (coefficient M n)*basisPoly n

theorem Q_eval (M:ℕ) (u:ℂ) : (Qpoly M).eval u=Q M u := by
  simp [Qpoly,Q,partialQ,basis_eval,Polynomial.eval_finsetSum]

theorem at_half (n:ℕ) : basis (n+1) (I/2)=0 := by
  induction n with
  | zero=>simp [basis_succ,basis,div_pow,Complex.I_sq] <;> ring
  | succ n ih=>rw [basis_succ,ih,zero_mul]

theorem Q_half (M:ℕ) : Q M (I/2)=1 := by
  unfold Q partialQ
  rw [Finset.sum_range_succ']
  simp only [at_half,mul_zero,sum_const_zero,zero_add];simp [coefficient,basis]

theorem Q_even (M:ℕ) (u:ℂ) : Q M (-u)=Q M u := by simp [Q,partialQ,even]
theorem Q_minus_half (M:ℕ) : Q M (-I/2)=1 := by
  rw [show -I/2= -(I/2) by ring,Q_even,Q_half]

theorem nonzero (M:ℕ) : Qpoly M≠0 := by
  intro bad
  have J:=Q_eval M (I/2)
  rw [bad,eval_zero,Q_half] at J
  norm_num at J

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.baxter
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.nonzero
