import AdS5CFT4.SUSY.BMNCohomologyLeibniz
import AdS5CFT4.SUSY.BMNCohomologyCartan
import Mathlib.LinearAlgebra.Quotient.Basic
/-! The honest selected BMN cohomology module ker(Q)/im(Q),
and the actual nonzero class of the previously certified gauge-traced
fermionic operator. The grade involution reverses Q. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
lemma K_parity(e:E):parityE (Koszul e)= -Koszul (parityE e):=by
 induction e using CliffordAlgebra.left_induction with
 | algebraMap r=>rw [Koszul_coeff,map_zero,parityE.commutes,Koszul_coeff,neg_zero]
 | add u v hu hv=>rw [map_add,map_add,map_add,hu,hv,neg_add]
 | ι_mul e v he=>
  change parityE (Koszul (ExteriorAlgebra.ι R v*e))=
   -Koszul (parityE (ExteriorAlgebra.ι R v*e))
  rw [K_ι,map_sub,map_smul,map_mul,parity_ι,he,map_mul,parity_ι,neg_mul,map_neg,neg_neg,K_ι]
  noncomm_ring
lemma wedge_parity(c:I)(e:E):parityE (wedge c e)= -wedge c (parityE e):=by
 change parityE (ExteriorAlgebra.ι R (fvec c)*e)= -(ExteriorAlgebra.ι R (fvec c)*parityE e)
 rw [map_mul,parity_ι,neg_mul]
theorem Q_odd(a:A):parity (Q a)= -Q (parity a):=by
 induction a using Finsupp.induction_linear with
 | zero=>simp
 | add u v hu hv=>simp only [map_add,hu,hv,neg_add]
 | single m e=>
  rw [Q_single,map_add,map_sum,parity_single,K_parity,Finsupp.single_neg,parity_single,Q_single,neg_add]
  congr 1
  simp_rw [map_smul,parity_single,wedge_parity,Finsupp.single_neg,smul_neg,Finset.sum_neg_distrib]

abbrev Closed:=LinearMap.ker Q
def Boundaries:Submodule R Closed:=(LinearMap.range Q).comap Closed.subtype
abbrev Cohom:=Closed ⧸ Boundaries
theorem image_closed(a:A):Q a∈Closed:=Q_nilpotent a
def representative:Closed:=⟨protected01,protected01_closed⟩
def fermionicClass:Cohom:=Submodule.Quotient.mk representative
theorem fermionicClass_nonzero:fermionicClass≠0:=by
 intro H
 have E:representative∈Boundaries:=(Submodule.Quotient.mk_eq_zero _).mp H
 have F:∃a:A,Q a=protected01:=E
 exact protected01_not_exact F
#print axioms Q_odd
#print axioms fermionicClass_nonzero
end AdS5CFT4.SUSY.BMNCohomology
