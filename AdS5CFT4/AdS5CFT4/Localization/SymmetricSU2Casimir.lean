import AdS5CFT4.Localization.SymmetricSU2Response
import Mathlib.Algebra.Polynomial.Derivative
/-! # Independent spin Casimir from the actual polynomial derivative action
On homogeneous degree-k monomials uʲvᵏ⁻ʲ, dehomogenizing v=1
gives E=X(k−X∂X), F=∂X and J₃=X∂X−k/2. These are actual
operators on the real polynomial ring, not the expected Casimir
entered as a matrix eigenvalue. Their action on every monomial
0≤j≤k reproduces the exact occupation weights, and their composed
operators give k(k+2)/4. This is the independent group-theory
normalization of the measured weak-coupling coefficient.
-/
open Polynomial Real
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSU2Casimir
open SymmetricSU2Response

abbrev P:=ℝ[X]
def e(k:ℕ)(p:P):P:=X*(C (k:ℝ)*p-X*derivative p)
def f(p:P):P:=derivative p
def z(k:ℕ)(p:P):P:=X*derivative p-C ((k:ℝ)/2)*p

theorem e_C(k:ℕ)(c:ℝ)(p:P):e k (C c*p)=C c*e k p:=by
  unfold e
  rw [derivative_C_mul]
  ring

theorem z_C(k:ℕ)(c:ℝ)(p:P):z k (C c*p)=C c*z k p:=by
  unfold z
  rw [derivative_C_mul]
  ring

theorem xderiv(j:ℕ):X*derivative ((X:P)^j)=C (j:ℝ)*X^j:=by
  cases j with
  | zero=>simp
  | succ j=>
    rw [derivative_X_pow]
    simp only [Nat.succ_sub_one]
    rw [pow_succ]
    ring

theorem e_pow(k j:ℕ):e k (X^j)=C ((k:ℝ)-j)*X^(j+1):=by
  unfold e
  rw [xderiv, pow_succ, map_sub]
  ring

theorem z_pow(k j:ℕ):z k (X^j)=C ((j:ℝ)-(k:ℝ)/2)*X^j:=by
  unfold z
  rw [xderiv,map_sub]
  ring

theorem f_pow(j:ℕ):f (X^j)=C (j:ℝ)*X^(j-1):=by
  exact derivative_X_pow j

theorem ef_pow(k j:ℕ):e k (f (X^j))=C ((j:ℝ)*((k:ℝ)-j+1))*X^j:=by
  cases j with
  | zero=>simp [f,e]
  | succ j=>
    rw [f_pow,Nat.succ_sub_one,e_C,e_pow,←mul_assoc,←map_mul]
    congr 1
    push_cast
    ring

theorem fe_pow(k j:ℕ):f (e k (X^j))=C (((k:ℝ)-j)*(j+1))*X^j:=by
  rw [e_pow]
  unfold f
  rw [derivative_C_mul,derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  rw [←mul_assoc,←map_mul]
  push_cast
  ring

theorem zz_pow(k j:ℕ):z k (z k (X^j))=C (((j:ℝ)-(k:ℝ)/2)^2)*X^j:=by
  rw [z_pow,z_C,z_pow,←mul_assoc,←map_mul,pow_two]

theorem ef_comm(k j:ℕ):e k (f (X^j))-f (e k (X^j))=C (2:ℝ)*z k (X^j):=by
  rw [ef_pow,fe_pow,z_pow,←sub_mul,←map_sub,←mul_assoc,←map_mul]
  congr 1
  ring

def casimir(k:ℕ)(p:P):P:=z k (z k p)+C (1/2:ℝ)*(e k (f p)+f (e k p))

theorem casimir_pow(k j:ℕ):casimir k (X^j)=C (quadraticCasimir k)*X^j:=by
  unfold casimir
  rw [zz_pow,ef_pow,fe_pow,←add_mul,←map_add,←mul_assoc,←map_mul,←add_mul,←map_add]
  congr 1
  unfold quadraticCasimir
  ring

theorem occupation_weight(k:ℕ)(j:Fin (k+1)):
    (2:P)*z k (X^j.val)=C (SymmetricSU2.weight k j)*X^j.val:=by
  rw [z_pow]
  change C (2:ℝ)*(C ((j.val:ℝ)-(k:ℝ)/2)*X^j.val)=_
  rw [←mul_assoc,←map_mul]
  unfold SymmetricSU2.weight
  congr 1
  ring

theorem highest(k:ℕ):e k (X^k)=0:=by rw [e_pow,sub_self,map_zero,zero_mul]
theorem lowest:f 1=0:=by simp [f]

theorem physical_group_dictionary(k:ℕ):
    ∀j:Fin (k+1),casimir k (X^j.val)=C (8*((k:ℝ)*(k+2)/32))*X^j.val:=by
  intro j
  rw [casimir_pow]
  unfold quadraticCasimir
  congr 1
  ring

#print axioms casimir_pow
#print axioms occupation_weight
#print axioms physical_group_dictionary
end AdS5CFT4.Localization.SymmetricSU2Casimir
