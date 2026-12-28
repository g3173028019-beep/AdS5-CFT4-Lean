import AdS5CFT4.Localization.CondensationTorusFusion
/-! # Conditional adjoint wall fusion in a genuine finite Hilbert sector
For *any* finite matrix wall D whose original adjoint composition
DᴴD is the slab condensation matrix, every nonzero electric sector
column is identically zero by positivity of the original Hermitian
Gram matrix. This is stronger than only checking D or C on a chosen
test function. The selected finite topological sector is not the
entire Hilbert space of 4d SYM.
-/
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
variable {N:ℕ} [NeZero N]
abbrev WallMatrix(N:ℕ):=Matrix (Flux3 N) (Flux3 N) ℂ
def Cmatrix:WallMatrix N:=diagonal (fun x↦if x=0 then (N:ℂ)^2 else 0)
theorem Cmatrix_action(ψ:State N):Cmatrix.mulVec ψ=condense ψ:=by
  classical
  ext q
  rw [actual_fusion,Cmatrix,Matrix.mulVec_diagonal]
  split_ifs <;> simp
theorem wall_column_vanishes(D:WallMatrix N)(H:Dᴴ*D=Cmatrix){a:Flux3 N}(A:a≠0):
    ∀i,D i a=0:=by
  classical
  have E:=congrArg (fun M:WallMatrix N↦M a a) H
  simp [Cmatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,A] at E
  have Q:∑i:Flux3 N,Complex.normSq (D i a)=0:=by
    have J:=congrArg Complex.re E
    simpa [Complex.normSq_apply,pow_two] using J
  intro i
  have J:Complex.normSq (D i a)=0:=
      (sum_eq_zero_iff_of_nonneg (fun j _↦Complex.normSq_nonneg _)).mp Q i (mem_univ i)
  exact Complex.normSq_eq_zero.mp J
theorem wall_annihilates(D:WallMatrix N)(H:Dᴴ*D=Cmatrix){a:Flux3 N}(A:a≠0):
    D.mulVec (chargedDelta a)=0:=by
  classical
  ext i
  change (∑j,D i j*(if j=a then 1 else 0))=0
  apply sum_eq_zero;intro j _
  by_cases E:j=a
  · subst j;simp [wall_column_vanishes D H A i]
  · simp [E]
theorem wall_not_injective(HN:1<N)(D:WallMatrix N)(H:Dᴴ*D=Cmatrix):
    ¬Function.Injective D.mulVec:=by
  obtain ⟨a,A⟩:=nonzero_charge N HN
  intro I
  have E:D.mulVec (chargedDelta a)=D.mulVec 0:=by
    rw [wall_annihilates D H A,Matrix.mulVec_zero]
  have J:=congrFun (I E) a
  simp [chargedDelta] at J
#print axioms Cmatrix_action
#print axioms wall_column_vanishes
#print axioms wall_not_injective
end AdS5CFT4.Localization.CondensationSlab
