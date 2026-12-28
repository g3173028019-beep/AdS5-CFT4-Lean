import AdS5CFT4.Perturbative.QSCHahnMomentSupport
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Trace

/-! The actual general-spin Hahn polynomial recurrence becomes a
finite, scaled tridiagonal Jacobi matrix (nonsymmetric basis).
Use upper entry 1 and lower β_j/S², so each closed path has finite
bounded weights. Every measured physical QSC root supplies a genuine
eigenvector, not a postulated matrix spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Matrix Finset

def walkMatrix(S:ℕ):Matrix (Fin S) (Fin S) ℝ:=fun i j=>
    (if j.val=i.val+1 then 1 else 0)+(if i.val=j.val+1 then jacBeta j.val/(S:ℝ)^2 else 0)

theorem sum_select {S:ℕ}(k:ℕ)(f:Fin S→ℝ):
    (∑j:Fin S,if j.val=k then f j else 0)=if H:k<S then f ⟨k,H⟩ else 0:=by
  classical
  by_cases H:k<S
  · rw [dif_pos H,Finset.sum_eq_single ⟨k,H⟩]
    · simp
    · intro j _ J
      apply if_neg
      intro E
      exact J (Fin.ext E)
    · simp
  · rw [dif_neg H]
    apply sum_eq_zero
    intro j _
    split
    · exfalso;omega
    · rfl

def plusRow(S:ℕ)(f:Fin S→ℝ)(i:Fin S):ℝ:=
    if H:i.val+1<S then f ⟨i.val+1,H⟩ else 0
def minusRow(S:ℕ)(f:Fin S→ℝ)(i:Fin S):ℝ:=
    if i.val=0 then 0 else jacBeta (i.val-1)/(S:ℝ)^2*f ⟨i.val-1,by omega⟩

theorem actual_walk_row(S:ℕ)(f:Fin S→ℝ)(i:Fin S):
    (walkMatrix S*ᵥf) i=plusRow S f i+minusRow S f i:=by
  unfold Matrix.mulVec dotProduct walkMatrix
  simp only [add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  rw [sum_select]
  unfold plusRow
  congr 1
  unfold minusRow
  by_cases I:i.val=0
  · rw [if_pos I]
    apply sum_eq_zero;intro j _
    exact if_neg (by omega)
  · rw [if_neg I]
    have L (j:Fin S):i.val=j.val+1↔j.val=i.val-1:=by omega
    simp_rw [L]
    rw [sum_select,dif_pos (by omega : i.val-1<S)]

def eigvec(S:ℕ)(a:Fin S):Fin S→ℝ:=fun j=>scaledValue (S:ℝ) (rootOrder S a) j.val
def eigval(S:ℕ)(a:Fin S):ℝ:=(rootOrder S a:ℝ)/(S:ℝ)

theorem physical_eigvec(S:ℕ)(a:Fin S):
    walkMatrix S*ᵥeigvec S a=eigval S a • eigvec S a:=by
  funext i
  have S0:0<(S:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  let u:ℝ:=rootOrder S a
  let v:=scaledValue (S:ℝ) u
  have Q:plusRow S (eigvec S a) i=v (i.val+1):=by
    unfold plusRow
    split
    · rfl
    · have H:i.val+1=S:=by omega
      rw [H]
      unfold v scaledValue u
      rw [actual_real_zero S a]
      simp
  rw [actual_walk_row,Q]
  change v (i.val+1)+minusRow S (eigvec S a) i=u/(S:ℝ)*v i.val
  by_cases I:i.val=0
  · simp [minusRow,I,v,scaled_value0]
    have E:=scaled_left (S:ℝ) u S0
    change u=(S:ℝ)*v 1 at E
    change v 1=u/(S:ℝ)
    apply (eq_div_iff S0.ne').mpr
    linear_combination -E
  · have H:=scaled_recurrence (S:ℝ) u S0 (i.val-1)
    have K:i.val-1+1=i.val:=by omega
    have L:i.val-1+2=i.val+1:=by omega
    change u*v (i.val-1+1)=(S:ℝ)*v (i.val-1+2)+jacBeta (i.val-1)/(S:ℝ)*v (i.val-1) at H
    rw [K,L] at H
    unfold minusRow
    rw [if_neg I]
    change v (i.val+1)+jacBeta (i.val-1)/(S:ℝ)^2*v (i.val-1)=u/(S:ℝ)*v i.val
    field_simp [S0.ne'] at H ⊢
    linear_combination -H

theorem physical_eigvec_ne(S:ℕ)(a:Fin S):eigvec S a≠0:=by
  intro E
  have A:=congrFun E ⟨0,Nat.zero_lt_of_lt a.isLt⟩
  simp [eigvec,scaled_value0] at A

theorem physical_eigval_inj(S:ℕ):Function.Injective (eigval S):=by
  intro i j H
  have S0:(S:ℝ)≠0:=by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  apply (rootOrder S).injective
  unfold eigval at H
  exact (div_left_inj' S0).mp H

theorem physical_eigvec_li(S:ℕ):LinearIndependent ℝ (eigvec S):=by
  apply Module.End.eigenvectors_linearIndependent' (walkMatrix S).mulVecLin (eigval S) (physical_eigval_inj S)
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr (physical_eigvec S i),physical_eigvec_ne S i⟩

def physicalBasis(S:ℕ):Module.Basis (Fin S) ℝ (Fin S→ℝ):=
    basisOfLinearIndependentOfCardEqFinrank' (eigvec S) (physical_eigvec_li S) (by simp)

theorem basis_read(S:ℕ)(i:Fin S):physicalBasis S i=eigvec S i:=by
  unfold physicalBasis;rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem actual_trace_moments(S r:ℕ):
    (walkMatrix S^r).trace=∑i:Fin S,(eigval S i)^r:=by
  have D:LinearMap.toMatrix (physicalBasis S) (physicalBasis S) (walkMatrix S).mulVecLin=
      Matrix.diagonal (eigval S):=by
    ext i j
    rw [LinearMap.toMatrix_apply,basis_read]
    change (physicalBasis S).repr (walkMatrix S*ᵥeigvec S j) i=_
    rw [physical_eigvec,←basis_read]
    by_cases H:i=j <;>simp [Matrix.diagonal_apply,Finsupp.single_apply,H,eq_comm]
  rw [←Matrix.trace_mulVecLin_eq,Matrix.mulVecLin_pow,
    LinearMap.trace_eq_matrix_trace ℝ (physicalBasis S),
    ←LinearMap.toMatrix_pow,D,diagonal_pow,Matrix.trace_diagonal]
  simp only [Pi.pow_apply]

#print axioms physical_eigvec
#print axioms actual_trace_moments
end AdS5CFT4.Perturbative.QSC.Hahn
