import AdS5CFT4.Perturbative.QSCHahnOrderedRoots

/-! Exact Newton power-sum readout of the first four
coefficients of a genuine finite reciprocal-root product.
This is not an asymptotic eigenvalue-density ansatz.
Derive the identities by actual finite product induction,
for arbitrary finite roots and multiplicities (indices
may have equal values), then apply to the measured Hahn
QSC roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset
open scoped BigOperators
variable {ι:Type*} [DecidableEq ι]

def recipProduct (s:Finset ι)(r:ι→ℂ):Polynomial ℂ:=∏ i∈s,(1-C (r i)*X)
def pSum (s:Finset ι)(r:ι→ℂ)(k:ℕ):ℂ:=∑i∈s,r i^k

theorem recip_insert(s:Finset ι)(r:ι→ℂ)(j:ι)(N:j∉s):
    recipProduct (insert j s) r=(1-C (r j)*X)*recipProduct s r:=by
  simp [recipProduct,prod_insert,N]

theorem recip_coeff_zero(s:Finset ι)(r:ι→ℂ):(recipProduct s r).coeff 0=1:=by
  induction s using Finset.induction_on with
  | empty=>simp [recipProduct]
  | @insert j s N ih=>
    rw [recip_insert s r j N,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul_zero,ih]
    simp

theorem recip_coeff_insert(s:Finset ι)(r:ι→ℂ)(j:ι)(N:j∉s)(k:ℕ):
    (recipProduct (insert j s) r).coeff (k+1)=
      (recipProduct s r).coeff (k+1)-r j*(recipProduct s r).coeff k:=by
  rw [recip_insert s r j N,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]

theorem actual_newton_first4(s:Finset ι)(r:ι→ℂ):
    let p:=pSum s r
    let c:ℕ→ℂ:=(recipProduct s r).coeff
    p 1+c 1=0 ∧
      p 2+c 1*p 1+2*c 2=0 ∧
      p 3+c 1*p 2+c 2*p 1+3*c 3=0 ∧
      p 4+c 1*p 3+c 2*p 2+c 3*p 1+4*c 4=0:=by
  induction s using Finset.induction_on with
  | empty=>simp only [pSum,recipProduct,sum_empty,prod_empty,zero_mul,mul_zero,zero_add,add_zero]
           norm_num [Polynomial.coeff_one]
  | @insert j s N ih=>
    simp only [pSum,Finset.sum_insert N] at *
    rcases ih with ⟨A,B,D,E⟩
    have K(k:ℕ): (recipProduct (insert j s) r).coeff (k+1)=
        (recipProduct s r).coeff (k+1)-r j*(recipProduct s r).coeff k:=
      recip_coeff_insert s r j N k
    have K1:(recipProduct (insert j s) r).coeff 1=(recipProduct s r).coeff 1-r j*(recipProduct s r).coeff 0:=K 0
    have K2:(recipProduct (insert j s) r).coeff 2=(recipProduct s r).coeff 2-r j*(recipProduct s r).coeff 1:=K 1
    have K3:(recipProduct (insert j s) r).coeff 3=(recipProduct s r).coeff 3-r j*(recipProduct s r).coeff 2:=K 2
    have K4:(recipProduct (insert j s) r).coeff 4=(recipProduct s r).coeff 4-r j*(recipProduct s r).coeff 3:=K 3
    simp only [K1,K2,K3,K4,recip_coeff_zero]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination A
    · linear_combination B-r j*A
    · linear_combination D-r j*B
    · linear_combination E-r j*D

#print axioms actual_newton_first4
end AdS5CFT4.Perturbative.QSC.Hahn
