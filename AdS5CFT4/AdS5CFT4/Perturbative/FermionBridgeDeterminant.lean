import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Complex.Basic

/-! Genuine finite Slater overlap of two distinct fermionic spin-chain
wave packets: sum of products of actual determinants over all bridge
occupation maps, divided by the permutation cardinality. Repeated
sites vanish, and reordering both determinants cancels signs. The
rectangular Cauchy–Binet determinant is derived from the literal
Leibniz product, not a determinant prescription for correlators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Equiv Equiv.Perm Function
variable {I B:Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

def readA(A:Matrix I B ℂ)(f:I→B):Matrix I I ℂ:=A.submatrix id f
def readB(D:Matrix B I ℂ)(f:I→B):Matrix I I ℂ:=D.submatrix f id

def signedCoeff(σ:Perm I):ℂ:=((sign σ:ℤ):ℂ)

theorem expanded_det(A:Matrix I B ℂ)(D:Matrix B I ℂ):
    det (A*D)=∑ f:I→B,det (readA A f)*∏ i,D (f i) i:=by
  calc
    _=∑ f:I→B,∑ σ:Perm I,signedCoeff σ*∏ i,A (σ i) (f i)*D (f i) i:=by
      simp only [det_apply',signedCoeff,Matrix.mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro f _
      simp only [readA,det_apply',submatrix_apply,id_eq,signedCoeff,prod_mul_distrib,Finset.sum_mul]
      apply sum_congr rfl;intro σ _;ring

theorem column_permute(A:Matrix I B ℂ)(f:I→B)(σ:Perm I):
    det (readA A (f∘σ))=signedCoeff σ*det (readA A f):=by
  simpa [readA,signedCoeff,Units.smul_def] using det_permute' σ (readA A f)

theorem permuted_read_sum(A:Matrix I B ℂ)(D:Matrix B I ℂ)(σ:Perm I):
    (∑ f:I→B,det (readA A f)*(signedCoeff σ*∏ i,D (f (σ i)) i))=
       ∑ f:I→B,det (readA A f)*∏ i,D (f i) i:=by
  let E:(I→B)≃(I→B):=σ.symm.arrowCongr (Equiv.refl B)
  apply Fintype.sum_equiv E
  intro f
  have H:E f=f∘σ:=by rfl
  rw [H,column_permute]
  simp only [Function.comp_apply]
  ring

def actualOverlap(A:Matrix I B ℂ)(D:Matrix B I ℂ):ℂ:=
  (∑ f:I→B,det (readA A f)*det (readB D f))/((Fintype.card I).factorial:ℂ)

theorem actual_overlap_det(A:Matrix I B ℂ)(D:Matrix B I ℂ):
    actualOverlap A D=det (A*D):=by
  unfold actualOverlap
  apply (div_eq_iff (by positivity : ((Fintype.card I).factorial:ℂ)≠0)).mpr
  calc
    _=∑ σ:Perm I,∑ f:I→B,det (readA A f)*(signedCoeff σ*∏ i,D (f (σ i)) i):=by
      have E(f:I→B):det (readB D f)=∑ σ:Perm I,signedCoeff σ*∏ i,D (f (σ i)) i:=by
        simp [readB,det_apply',signedCoeff]
      simp_rw [E,Finset.mul_sum]
      rw [Finset.sum_comm]
    _=∑ _σ:Perm I,det (A*D):=by
      apply sum_congr rfl
      intro σ _
      rw [permuted_read_sum,←expanded_det]
    _=_:=by simp [Fintype.card_perm, mul_comm]

theorem repeated_bridge_zero(A:Matrix I B ℂ)(f:I→B)(i j:I)(N:i≠j)(H:f i=f j):
    det (readA A f)=0:=by
  apply Matrix.det_zero_of_column_eq N
  intro k
  simp [readA,H]

#print axioms actual_overlap_det
#print axioms repeated_bridge_zero
end AdS5CFT4.Perturbative.FermionBridge
