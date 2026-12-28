import AdS5CFT4.SUSY.BMNCohomologyGrassmann
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Order
/-! The actual SU(2) BMN polynomial complex, including arbitrary
powers of all three even field-strength coordinates. A finite f's
monomial coefficient is an actual nine-mode exterior polynomial
over the nine scalar coordinates. Q uses the true left contraction
on its odd coefficients and weighted exponent decrement with left
wedge in the f derivative, not independent formal symbols.
Nilpotency on all polynomial superpositions is proved from its
letter Jacobi identity and actual exterior signs. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
abbrev Exp:=I→₀ℕ
abbrev A:=Exp→₀E
abbrev EndA:=A→ₗ[R]A
def drop(c:I)(m:Exp):Exp:=m-Finsupp.single c 1
def P:EndA:=Finsupp.lsum R (fun m=>(Finsupp.lsingle m).comp Koszul)
def F(c:I):EndA:=Finsupp.lsum R
 (fun m:Exp=>(m c:R) • ((Finsupp.lsingle (drop c m)).comp (wedge c)))
def Q:EndA:=P+F 0+F 1+F 2
lemma P_single(m:Exp)(e:E):P (Finsupp.single m e)=Finsupp.single m (Koszul e):=by
 rw [P,Finsupp.lsum_single];rfl
lemma F_single(c:I)(m:Exp)(e:E):
 F c (Finsupp.single m e)=(m c:R) • Finsupp.single (drop c m) (wedge c e):=by
 rw [F,Finsupp.lsum_single];rfl
theorem Q_single(m:Exp)(e:E):
 Q (Finsupp.single m e)=Finsupp.single m (Koszul e)+
   ∑c:I,(m c:R) • Finsupp.single (drop c m) (wedge c e):=by
 simp only [Q,LinearMap.add_apply,P_single,F_single,Fin.sum_univ_three]
 abel
lemma drop_other(c d:I)(h:c≠d)(m:Exp):drop c m d=m d:=by
 simp [drop,Finsupp.tsub_apply,Finsupp.single_eq_of_ne h.symm]
lemma drop_comm(c d:I)(m:Exp):drop c (drop d m)=drop d (drop c m):=by
 ext i
 simp only [drop,Finsupp.tsub_apply]
 omega
lemma P_square:P*P=0:=by
 apply Finsupp.lhom_ext
 intro m e
 change P (P (Finsupp.single m e))=0
 rw [P_single,P_single,Koszul_square,Finsupp.single_zero]
lemma F_double(c d:I)(m:Exp)(e:E):
 F c (F d (Finsupp.single m e))=((m d:R)*(drop d m c:R)) •
   Finsupp.single (drop c (drop d m)) (wedge c (wedge d e)):=by
 rw [F_single,map_smul,F_single,smul_smul]
lemma F_square(c:I):F c*F c=0:=by
 apply Finsupp.lhom_ext
 intro m e
 change F c (F c (Finsupp.single m e))=0
 rw [F_double,wedge_square,Finsupp.single_zero,smul_zero]
lemma F_anticomm(c d:I):F c*F d+F d*F c=0:=by
 by_cases h:c=d
 · subst d;rw [F_square,add_zero]
 apply Finsupp.lhom_ext
 intro m e
 change F c (F d (Finsupp.single m e))+F d (F c (Finsupp.single m e))=0
 rw [F_double,F_double,drop_other d c (Ne.symm h),drop_other c d h,drop_comm c d,
  wedge_anti c d,Finsupp.single_neg,mul_comm (m d:R) (m c:R),smul_neg,neg_add_cancel]
lemma mixed_anti(c:I):P*F c+F c*P=0:=by
 apply Finsupp.lhom_ext
 intro m e
 change P (F c (Finsupp.single m e))+F c (P (Finsupp.single m e))=0
 rw [F_single,map_smul,P_single,P_single,F_single,←smul_add,←Finsupp.single_add,
   mixed_anticomm,neg_add_cancel,Finsupp.single_zero,smul_zero]
/-- Full nilpotent linear operator on the actual polynomial complex,
including the even f field-strength coordinates. -/
theorem Q_square:Q*Q=0:=by
 unfold Q
 have E:(P+F 0+F 1+F 2)*(P+F 0+F 1+F 2)=
   P*P+F 0*F 0+F 1*F 1+F 2*F 2+
   (P*F 0+F 0*P)+(P*F 1+F 1*P)+(P*F 2+F 2*P)+
   (F 0*F 1+F 1*F 0)+(F 0*F 2+F 2*F 0)+(F 1*F 2+F 2*F 1):=by noncomm_ring
 rw [E,P_square,F_square,F_square,F_square,mixed_anti,mixed_anti,mixed_anti,
  F_anticomm,F_anticomm,F_anticomm]
 simp
theorem Q_nilpotent(a:A):Q (Q a)=0:=by
 have H:=LinearMap.congr_fun Q_square a
 exact H
def scalarLetter(m c:I):A:=Finsupp.single 0 (algebraMap R E (phi m c))
def oddLetter(m c:I):A:=Finsupp.single 0 (psi m c)
def fieldLetter(c:I):A:=Finsupp.single (Finsupp.single c 1) 1
theorem actual_Qscalar(m c:I):Q (scalarLetter m c)=0:=by
 rw [scalarLetter,Q_single,Koszul_coeff]
 simp
theorem actual_Qpsi(m c:I):Q (oddLetter m c)=Finsupp.single 0 (algebraMap R E (qval m c)):=by
 rw [oddLetter,Q_single,Koszul_psi]
 simp
theorem actual_Qf(c:I):Q (fieldLetter c)=Finsupp.single 0 (wedge c 1):=by
 rw [fieldLetter,Q_single]
 have H:Koszul (1:E)=0:=CliffordAlgebra.contractLeft_one _ _
 rw [H,Finsupp.single_zero,zero_add]
 rw [Finset.sum_eq_single c]
 · simp [drop]
 · intro j _ hj
   simp [Finsupp.single_eq_of_ne hj]
 · simp
#print axioms Q_square
#print axioms Q_nilpotent
#print axioms actual_Qscalar
#print axioms actual_Qpsi
#print axioms actual_Qf
end AdS5CFT4.SUSY.BMNCohomology
