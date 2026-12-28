import AdS5CFT4.SUSY.CompactMixedCenteredMatrixRelations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
/-! Cayley-Hamilton must be applied to the actual commutative
subalgebra of even creation operators, not the ambient mixed
noncommutative operator ring. The centered scalar entries really
belong to that subalgebra. -/
noncomputable section
open BigOperators Matrix Polynomial
open scoped IsMulCommutative
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def scalarCreatorAlg(N:ℕ):Subalgebra ℂ (Op N):=
  Algebra.adjoin ℂ (Set.range (fun p:Color N=>BC p))
instance scalarCreatorComm(N:ℕ):IsMulCommutative (scalarCreatorAlg N):=by
  unfold scalarCreatorAlg
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ _
  exact BC_commute p q

lemma BC_scalar_mem{N:ℕ}(p:Color N):BC p∈scalarCreatorAlg N:=Algebra.subset_adjoin ⟨p,rfl⟩
lemma TB_scalar_mem(N:ℕ):TB N∈scalarCreatorAlg N:=by
  unfold TB
  exact Subalgebra.sum_mem _ fun i _=>BC_scalar_mem (i,i)
lemma cartBC_scalar_mem{N:ℕ}(i j:Fin N):cartBC i j∈scalarCreatorAlg N:=by
  unfold cartBC
  apply Subalgebra.sub_mem _ (BC_scalar_mem _) _
  by_cases E:i=j
  · rw [if_pos E];exact Subalgebra.smul_mem _ (TB_scalar_mem N) _
  · rw [if_neg E];exact Subalgebra.zero_mem _
def scalarCreatorMat(N:ℕ):Matrix (Fin N) (Fin N) (scalarCreatorAlg N):=fun i j=>⟨cartBC i j,cartBC_scalar_mem i j⟩
lemma scalarCreatorMat_read(N:ℕ):
    (scalarCreatorMat N).map (scalarCreatorAlg N).val.toRingHom=relZ N:=by
  ext i j
  change cartBC i j=relZ N i j
  rw [relZ_read]

theorem actual_scalar_CayleyHamilton(N:ℕ):
    aeval (scalarCreatorMat N) (scalarCreatorMat N).charpoly=0:=
  Matrix.aeval_self_charpoly (scalarCreatorMat N)

lemma scalarCreatorAlg_stable(N:ℕ)(A:scalarCreatorAlg N):relStable (A:Op N):=by
  have H:(A:Op N)∈Algebra.adjoin ℂ (Set.range (fun p:Color N=>BC p)):=A.property
  induction H using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨p,rfl⟩:=hx;exact relStable_BC p
  | algebraMap r=>intro v hv
    change r • v∈relationSpan N
    exact (relationSpan N).smul_mem r hv
  | add x y hx hy ih jh=>exact relStable_add ih jh
  | mul x y hx hy ih jh=>exact relStable_mul ih jh

#print axioms actual_scalar_CayleyHamilton
#print axioms scalarCreatorAlg_stable
end AdS5CFT4.SUSY.CompactMixed
