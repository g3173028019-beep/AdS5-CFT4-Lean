import AdS5CFT4.Moduli.CoulombRegulatedRotorCubic
import AdS5CFT4.Moduli.CoulombRegulatedOperators
/-! Carry the ordered spin triple equality into three independent
arbitrary common mode-space matrices. Orders of the spacetime
curvature insertions and resolvents are never symmetrized. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ σ:Type*}[Fintype κ][DecidableEq κ][Fintype σ][DecidableEq σ]
lemma spinKernel_sub(A B:I10→I10→Matrix σ σ ℂ)(R:Curv κ):
 spinKernel (fun i j=>A i j-B i j) R=spinKernel A R-spinKernel B R:=by
 have E(i j:I10):((A i j-B i j) ⊗ₖ R i j)=A i j ⊗ₖ R i j-B i j ⊗ₖ R i j:=by
  apply Matrix.ext;intro p q;simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
 unfold spinKernel
 simp only [E,Finset.sum_sub_distrib]
lemma spinKernel_smul(c:ℂ)(A:I10→I10→Matrix σ σ ℂ)(R:Curv κ):
 spinKernel (fun i j=>c • A i j) R=c • spinKernel A R:=by
 unfold spinKernel
 simp only [Matrix.smul_kronecker,←Finset.smul_sum]
lemma spinKernel_swapped(A:I10→I10→Matrix σ σ ℂ)(R:Curv κ)
 (hs:∀i j,R j i= -R i j):
 spinKernel (fun i j=>A j i) R= -spinKernel A R:=by
 unfold spinKernel
 rw [Finset.sum_comm (f:=fun i j=>A j i ⊗ₖ R i j)]
 have E(i j:I10):A i j ⊗ₖ R j i= -(A i j ⊗ₖ R i j):=by
  rw [hs i j]
  apply Matrix.ext;intro p q;simp only [Matrix.kroneckerMap_apply,Matrix.neg_apply,mul_neg]
 simp only [E,Finset.sum_neg_distrib]
theorem vector_actual_rotation(R:Curv κ)(hs:∀i j,R j i= -R i j):
 vectorInsertion R= -spinKernel jV R:=by
 unfold vectorInsertion vSpin jV
 rw [spinKernel_sub,spinKernel_swapped _ R hs]
 module
theorem fermion_actual_rotation(R:Curv κ)(hs:∀i j,R j i= -R i j):
 fermionInsertion R= -spinKernel jF R:=by
 unfold fermionInsertion fSpin jF
 rw [spinKernel_smul,spinKernel_sub,spinKernel_swapped _ R hs]
 module
lemma pair_sum_kernel(A:I10→I10→Matrix σ σ ℂ)(R:Curv κ):
 spinKernel A R=∑p:I10×I10,A p.1 p.2 ⊗ₖ R p.1 p.2:=by
 rw [Fintype.sum_prod_type];rfl
lemma swap3(f:(I10×I10)→(I10×I10)→(I10×I10)→ℂ):
 (∑z,∑y,∑x,f x y z)=∑x,∑y,∑z,f x y z:=by
 calc
  _=∑z,∑x,∑y,f x y z:=by apply Finset.sum_congr rfl;intro z _;rw [Finset.sum_comm]
  _=∑x,∑z,∑y,f x y z:=Finset.sum_comm
  _=_:=by apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
lemma kernel_three(A:I10→I10→Matrix σ σ ℂ)(R S T:Curv κ):
 (spinKernel A R*spinKernel A S*spinKernel A T).trace=
 ∑p:I10×I10,∑q:I10×I10,∑r:I10×I10,
   (A p.1 p.2*A q.1 q.2*A r.1 r.2).trace*
       (R p.1 p.2*S q.1 q.2*T r.1 r.2).trace:=by
 simp only [pair_sum_kernel,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,
   ←Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
 rw [swap3]
theorem actual_ordered_cubic(R S T:Curv κ)
 (hr:∀i j,R j i= -R i j)(hs:∀i j,S j i= -S i j)(ht:∀i j,T j i= -T i j):
 (fermionInsertion R*fermionInsertion S*fermionInsertion T).trace=
 2*(vectorInsertion R*vectorInsertion S*vectorInsertion T).trace:=by
 rw [fermion_actual_rotation R hr,fermion_actual_rotation S hs,fermion_actual_rotation T ht,
     vector_actual_rotation R hr,vector_actual_rotation S hs,vector_actual_rotation T ht]
 simp only [neg_mul_neg,mul_neg,neg_mul,neg_neg,Matrix.trace_neg]
 rw [kernel_three,kernel_three]
 simp only [true_ordered_rotor_cubic]
 simp only [mul_assoc,←Finset.mul_sum]
theorem nonlocal_cubic_cancellation(J H L:Mode κ)(R S T:Curv κ)
 (hr:∀i j,R j i= -R i j)(hs:∀i j,S j i= -S i j)(ht:∀i j,T j i= -T i j):
 (fermionInsertion (leftCurv J R)*fermionInsertion (leftCurv H S)*fermionInsertion (leftCurv L T)).trace=
 2*(vectorInsertion (leftCurv J R)*vectorInsertion (leftCurv H S)*vectorInsertion (leftCurv L T)).trace:=
 actual_ordered_cubic _ _ _ (left_skew J R hr) (left_skew H S hs) (left_skew L T ht)
#print axioms nonlocal_cubic_cancellation
end AdS5CFT4.Moduli.RegulatedW
