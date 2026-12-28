import AdS5CFT4.Moduli.LocalizedSphere8
import Mathlib.LinearAlgebra.Matrix.Permutation
/-! If an S⁵-localized horizon selects a point, the geometrical
rotation stabilizer is SO(5), embedded in SO(6). This is the actual
orthogonal matrix stabilizer at the north point, not a supposition
about a CFT vacuum or a claim that such a black hole exists. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Matrix
open scoped BigOperators Matrix
abbrev Six:=Fin 1 ⊕ Fin 5
abbrev Mat6:=Matrix Six Six ℝ
abbrev Mat5:=Matrix (Fin 5) (Fin 5) ℝ
def rotation {I:Type*}[Fintype I][DecidableEq I](M:Matrix I I ℝ):Prop:=Mᵀ*M=1∧M.det=1
def north:Six→ℝ | Sum.inl _=>1 | Sum.inr _=>0
def fixesNorth(M:Mat6):Prop:=∀i,M i (Sum.inl 0)=north i
def lower(M:Mat6):Mat5:=fun i j=>M (Sum.inr i) (Sum.inr j)
def block(R:Mat5):Mat6:=Matrix.fromBlocks (1:Matrix (Fin 1) (Fin 1) ℝ) 0 0 R

theorem north_row {M:Mat6}(h:rotation M)(fix:fixesNorth M)(j:Six):M (Sum.inl 0) j=north j:=by
  have e:=congrArg (fun Q:Mat6=>Q (Sum.inl 0) j) h.1
  change ∑k:Six,M k (Sum.inl 0)*M k j=(1:Mat6) (Sum.inl 0) j at e
  have ff(i:Six):M i (Sum.inl 0)=north i:=fix i
  simp_rw [ff] at e
  rcases j with j|j
  · fin_cases j
    simp [Fintype.sum_sum_type,Fin.sum_univ_one,north,Matrix.one_apply] at e ⊢
    exact e
  · simpa [Fintype.sum_sum_type,Fin.sum_univ_one,north,Matrix.one_apply] using e
theorem north_block {M:Mat6}(h:rotation M)(fix:fixesNorth M):M=block (lower M):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j
    simpa [block,north] using fix (Sum.inl 0)
  · fin_cases i
    simpa [block,north] using north_row h fix (Sum.inr j)
  · fin_cases j
    simpa [block,north] using fix (Sum.inr i)
  · rfl
theorem block_rotation_iff(R:Mat5):rotation (block R)↔rotation R:=by
  have e:(block R)ᵀ*block R=block (Rᵀ*R):=by
    unfold block
    simp [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
  have f:(block R).det=R.det:=by unfold block;rw [det_fromBlocks_zero₂₁,det_one,one_mul]
  unfold rotation
  rw [e,f]
  have i:block (1:Mat5)=(1:Mat6):=Matrix.fromBlocks_one
  constructor
  · rintro ⟨eq,d⟩
    rw [←i] at eq
    have h:Rᵀ*R=1:=by ext a b;exact congrArg (fun M:Mat6=>M (Sum.inr a) (Sum.inr b)) eq
    exact ⟨h,d⟩
  · rintro ⟨eq,d⟩
    rw [eq,i]
    exact ⟨rfl,d⟩
theorem block_fixes(R:Mat5):fixesNorth (block R):=by
  intro i
  rcases i with i|i
  · fin_cases i;simp [block,north]
  · simp [block,north]
theorem actual_point_stabilizer(M:Mat6):rotation M∧fixesNorth M↔
    ∃!R:Mat5,rotation R∧M=block R:=by
  constructor
  · rintro ⟨h,f⟩
    have e:=north_block h f
    have r:rotation (lower M):=(block_rotation_iff _).mp (e ▸ h)
    refine ⟨lower M,⟨r,e⟩,?_⟩
    intro R hR
    rw [hR.2]
    rfl
  · rintro ⟨R,h,_⟩
    rw [h.2]
    exact ⟨(block_rotation_iff R).mpr h.1,block_fixes R⟩

#print axioms actual_point_stabilizer
end AdS5CFT4.Moduli.Localized
