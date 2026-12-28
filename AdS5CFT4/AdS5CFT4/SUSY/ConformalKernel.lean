import AdS5CFT4.SUSY.ConformalBulk
import AdS5CFT4.SUSY.ScalarComplexify
import AdS5CFT4.SUSY.ExteriorKernel

/-! # Kernel of the actual SU(2,2) action on AdS ambient six-vectors
Complexification uses the existing compact-six basis by an explicit change of
two complementary coordinate signs. The common GL(4,ℂ) exterior-square
kernel is used once, not a separate classification of two unrelated groups. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open scoped Matrix
open AdS5CFT4.SUSY.Scalar
open AdS5CFT4.SUSY.Conformal

private def mask (i j : Fin 4) : Prop := ((i = 1) ∧ (j.val ≥ (2 : ℕ))) ∨ ((j = 1) ∧ (i.val ≥ (2 : ℕ)))
private instance (i j : Fin 4) : Decidable (mask i j) := by unfold mask; infer_instance
private def switch (M : FourByFour) : FourByFour := fun i j ↦ if mask i j then -M i j else M i j

private theorem switch_twice (M : FourByFour) : switch (switch M)=M := by
  ext i j; by_cases h:mask i j <;> simp [switch,h]
private theorem switch_add (M N : FourByFour) : switch (M+N)=switch M+switch N := by
  ext i j; by_cases h:mask i j <;> simp [switch,h,add_comm]
private theorem switch_smul (c : ℂ) (M : FourByFour) : switch (c • M)=c • switch M := by
  ext i j; by_cases h:mask i j <;> simp [switch,h]
private theorem switch_skew {M : FourByFour} (h : M.transpose= -M) : (switch M).transpose= -switch M := by
  ext i j
  have hswap : mask j i ↔ mask i j := or_comm
  simp only [switch,Matrix.transpose_apply,Matrix.neg_apply,skew_reverses h i j]
  by_cases a:mask i j <;> simp [hswap,a]
private theorem coords_switch (z : Three) : switch (pack z)=pack22 z := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [switch,mask,pack,pack22]

theorem span22 {M : FourByFour} (h : M.transpose= -M) :
    ∃ z w : Three, M=pack22 z+Complex.I • pack22 w := by
  obtain ⟨⟨z,w⟩,hz,-⟩ := skew_complexification (switch_skew h)
  refine ⟨z,w,?_⟩
  have e := congrArg switch hz
  simpa only [combine,switch_add,switch_smul,coords_switch,switch_twice] using e.symm

theorem kernel22 {A : FourByFour} (ha : Special22 A) :
    (∀X, bulk A X=X) ↔ A=1 ∨ A= -1 := by
  constructor
  · intro fixes
    apply (ExteriorKernel.kernel A (ha.2 ▸ isUnit_one)).mp
    have onreal (z : Three) : transform A (pack22 z)=pack22 z := by
      have e:=congrArg compactCoords (fixes (ambientCoords z))
      rw [bulk_apply,compact_ambient,compact_ambient] at e
      rw [← genuine_action ha,e]
    intro M hM
    obtain ⟨z,w,rfl⟩ := span22 hM
    calc
      _ = transform A (pack22 z)+Complex.I • transform A (pack22 w) := by
        simp [transform,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [onreal,onreal]
  · rintro (rfl|rfl) X <;> simp [bulk_apply,action22,transform,read_pack22,ambient_compact]

#print axioms kernel22
end AdS5CFT4.SUSY.ProjectiveSix
