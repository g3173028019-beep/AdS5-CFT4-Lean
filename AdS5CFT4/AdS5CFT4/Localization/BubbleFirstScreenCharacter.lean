import Mathlib

/-! SU(2) first screened stratum at arbitrary fused magnetic charge.
Gomis--Okuda--Pestun arXiv:1105.2568v1 Eqs.(7.10),(7.20),(7.21).
Doubled weights make p=m+2,q=m. The literal character is a chain
of m+1 nodes, each exactly one-dimensional. The first-screen
restriction, not arbitrary p,q, is essential. -/
open Finset LaurentPolynomial
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def factor:LaurentPolynomial ℤ:=T 2+T (-2)-2

theorem factor_ne:factor≠0:=by
  intro H
  have J:=congrArg (fun f:LaurentPolynomial ℤ=>f.coeff (2:ℤ)) H
  unfold factor at J
  have E:(2:LaurentPolynomial ℤ)=C (2:ℤ):=by simp
  rw [E,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_add] at J
  change (T (2:ℤ):LaurentPolynomial ℤ).coeff 2+(T (-2:ℤ)).coeff 2-(C (2:ℤ)).coeff 2=0 at J
  rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_pos (rfl:(2:ℤ)=2),
    LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_neg (by decide:(-2:ℤ)≠2),C_apply,if_neg (by decide:(2:ℤ)≠0)] at J
  omega

def chain(m:ℕ):LaurentPolynomial ℤ:=∑i∈range (m+1),T ((m:ℤ)-2*(i:ℤ))

theorem chain_zero:chain 0=1:=by simp [chain]

theorem chain_succ(m:ℕ):chain (m+1)=T ((m:ℤ)+1)+T (-1)*chain m:=by
  unfold chain
  rw [sum_range_succ',mul_sum]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Int.ofNat_eq_coe,mul_zero,sub_zero]
  rw [add_comm (∑x∈range (m+1),T ((m:ℤ)+1-2*((x:ℤ)+1)))]
  congr 1
  apply sum_congr rfl;intro i _
  rw [←LaurentPolynomial.T_add]
  congr 1;push_cast;ring

theorem factor_chain(m:ℕ):factor*chain m=T ((m:ℤ)+2)+T (-((m:ℤ)+2))-T m-T (-(m:ℤ)):=by
  induction m with
  | zero=>rw [chain_zero,mul_one];simp [factor];ring
  | succ m IH=>
    rw [chain_succ,mul_add,show factor*(T (-1)*chain m)=T (-1)*(factor*chain m) by ring,IH]
    unfold factor
    simp only [add_mul,sub_mul,mul_add,mul_sub,←LaurentPolynomial.T_add,Nat.cast_add,Nat.cast_one]
    have A:(2:LaurentPolynomial ℤ)*T ((m:ℤ)+1)=T ((m:ℤ)+1)+T ((m:ℤ)+1):=by ring
    rw [A]
    congr 0
    -- Normalize exponents before canceling the Laurent monomials.
    <;> try ring_nf
    <;> try ring

theorem unique_chain(m:ℕ)(K:LaurentPolynomial ℤ)
    (H:T ((m:ℤ)+2)+T (-((m:ℤ)+2))=T m+T (-(m:ℤ))+factor*K):K=chain m:=by
  apply mul_left_cancel₀ factor_ne
  rw [factor_chain]
  linear_combination -H

theorem coeff_sum_eval (S:Finset ℕ)(f:ℕ→LaurentPolynomial ℤ)(k:ℤ):
    (∑i∈S,f i).coeff k=∑i∈S,(f i).coeff k:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | insert i S I IH=>rw [sum_insert I,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,IH,sum_insert I]

theorem chain_coeff_at(m:ℕ)(i:ℕ)(I:i ≤ m):
    (chain m).coeff ((m:ℤ)-2*(i:ℤ))=1:=by
  unfold chain
  rw [coeff_sum_eval,sum_eq_single i]
  · rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_pos rfl]
  · intro j J E
    rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_neg]
    intro H;apply E
    omega
  · intro J;exact False.elim (J (mem_range.mpr (by omega)))

theorem chain_coeff_away(m:ℕ)(k:ℤ)(H:∀i ≤ m,k≠(m:ℤ)-2*(i:ℤ)):
    (chain m).coeff k=0:=by
  unfold chain
  rw [coeff_sum_eval]
  apply sum_eq_zero;intro i I
  rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_neg]
  exact fun E=>H i (by have:=mem_range.mp I;omega) E.symm

#print axioms unique_chain
#print axioms chain_coeff_at
end AdS5CFT4.Localization.BubbleFirstScreen
end
