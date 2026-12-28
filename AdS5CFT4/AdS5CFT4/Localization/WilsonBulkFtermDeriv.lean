import Mathlib
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! Actual two-flavor holomorphic matrix-word derivatives, with
literal independent scalar matrix coordinates. Physical bulk
one-loop vertex is the two-flavor specialization of original
Perturbative.HolomorphicFtermVertex (source SHA
50d80f2589b25c2ff11bd93a32ca2bc1ace023bd5db3d99bf8e4b7d72b9b7e3c).
Here only original polynomial operations are required, without
restoring the unrelated 18-leaf old creation-adjoint closure.
No physical Wilson endpoint correction is asserted. -/
noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace AdS5CFT4.Localization.WilsonBulkFterm
variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev Poly(ι:Type*):=MvPolynomial (Fin 2×ι×ι) ℂ
abbrev M(ι:Type*):=Matrix ι ι (Poly ι)
def letter(a:Fin 2):M ι:=fun i j=>MvPolynomial.X (a,i,j)
def Z:M ι:=letter 0
def X:M ι:=letter 1
def E(i j:ι):M ι:=Matrix.single i j 1

def d(c:Fin 2×ι×ι)(A:M ι):M ι:=fun i j=>pderiv c (A i j)

theorem d_mul(c:Fin 2×ι×ι)(A B:M ι):
    d c (A*B)=d c A*B+A*d c B:=by
  apply Matrix.ext;intro i j
  simp only [d,Matrix.mul_apply,Matrix.add_apply,map_sum,pderiv_mul,sum_add_distrib]

theorem d_one(c:Fin 2×ι×ι):d c (1:M ι)=0:=by
  apply Matrix.ext;intro i j
  by_cases H:i=j <;> simp [d,Matrix.one_apply,H]

theorem d_letter(a b:Fin 2)(u v:ι):d (a,u,v) (letter b)=if a=b then E u v else 0:=by
  apply Matrix.ext;intro i j
  by_cases H:a=b
  · subst b
    by_cases I:i=u∧j=v
    · rcases I with ⟨rfl,rfl⟩;simp [d,letter,E]
    · have K:(a,i,j)≠(a,u,v):=by simpa [Prod.mk.injEq] using I
      have J:¬(u=i∧v=j):=by tauto
      simp [d,letter,E,Matrix.single_apply,MvPolynomial.pderiv_X_of_ne K,J]
  · have K:(b,i,j)≠(a,u,v):=by simp [Prod.mk.injEq,Ne.symm H]
    simp [d,letter,H,MvPolynomial.pderiv_X_of_ne K]

theorem d_comm(c b:Fin 2×ι×ι)(A:M ι):d c (d b A)=d b (d c A):=by
  apply Matrix.ext;intro i j
  exact pderiv_comm c b (A i j)

theorem d_power(c:Fin 2×ι×ι)(A:M ι)(s:ℕ):
    d c (A^s)=∑l∈range s,A^l*d c A*A^(s-1-l):=by
  induction s with
  | zero=>simp [d_one]
  | succ s IH=>
    rw [pow_succ,d_mul,IH,Finset.sum_mul,sum_range_succ]
    simp only [Nat.add_sub_cancel,tsub_self,pow_zero,mul_one]
    have Hsum:(∑l∈range s,(A^l*d c A*A^(s-1-l))*A)=
        ∑l∈range s,A^l*d c A*A^(s-l):=by
      apply sum_congr rfl;intro l L
      have H:l<s:=mem_range.mp L
      rw [Matrix.mul_assoc,←pow_succ,show s-1-l+1=s-l by omega]
    rw [Hsum]

theorem dZpow(u v:ι)(s:ℕ):
    d (0,u,v) ((Z:M ι)^s)=∑l∈range s,Z^l*E u v*Z^(s-1-l):=by
  rw [d_power]
  simp [Z,d_letter]

theorem dXpow(u v:ι)(s:ℕ):d (1,u,v) ((Z:M ι)^s)=0:=by
  rw [d_power]
  simp [Z,d_letter]

theorem dX_word(u v:ι)(s:ℕ):d (1,u,v) (X*(Z:M ι)^s)=E u v*Z^s:=by
  rw [d_mul,dXpow]
  simp [X,d_letter]
theorem dZ_unit(u v i j:ι):d (0,u,v) (E i j)=0:=by
  apply Matrix.ext;intro a b
  by_cases H:i=a∧j=b <;>simp [d,E,Matrix.single_apply,H]

theorem mixed_word(u v i j:ι)(s:ℕ):
    d (0,u,v) (d (1,i,j) (X*(Z:M ι)^s))=
      ∑l∈range s,(E i j*Z^l*E u v)*Z^(s-1-l):=by
  rw [dX_word,d_mul,dZ_unit,dZpow,zero_mul,zero_add,Finset.mul_sum]
  apply sum_congr rfl;intro l _
  simp only [Matrix.mul_assoc]

#print axioms d_letter
#print axioms d_power
#print axioms mixed_word
end AdS5CFT4.Localization.WilsonBulkFterm
