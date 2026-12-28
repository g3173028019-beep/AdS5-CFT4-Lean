import AdS5CFT4.SUSY.PWMMInstantonPhysical
import AdS5CFT4.SUSY.PWMMEquation
/-! The true finite-color Gauss constraint vanishes on the
self-dual Euclidean trajectory. In fact the original magnetic
curvature obeys the commutator Bianchi identity for arbitrary
three matrices, not just the selected proportional blocks. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Matrix Finset AdS5CFT4.Gauge
open scoped BigOperators Matrix

lemma bracket_add_inst {N:ℕ}(X Y Z:CMat N):
    bracket X (Y+Z)=bracket X Y+bracket X Z:=by
  simp [bracket,mul_add,add_mul];abel
lemma bracket_smul_inst {N:ℕ}(X Y:CMat N)(z:ℂ):
    bracket X (z • Y)=z • bracket X Y:=by
  simp [bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem actual_magnetic_gauss {N:ℕ}(R:ℝ)(Y:XYZ N):
    ∑i:Fin 3,bracket (Y i) (magnetic R Y i)=0 := by
  simp_rw [magnetic_read,bracket_add_inst,bracket_smul_inst]
  simp only [show ∀i:Fin 3,bracket (Y i) (Y i)=0 from fun i=>by simp [bracket],smul_zero,zero_add,
    Fin.sum_univ_three,cyc₁,cyc₂]
  norm_num
  simp only [←neg_smul]
  rw [←smul_add,←smul_add]
  have E:bracket (Y 0) (bracket (Y 1) (Y 2))+bracket (Y 1) (bracket (Y 2) (Y 0))+
      bracket (Y 2) (bracket (Y 0) (Y 1))=0 := by
    unfold bracket
    noncomm_ring
  rw [E,smul_zero]

theorem original_Gauss_zero (R t:ℝ):
    fieldDiv R (Ac 0 (X R t)) (Fup R (X R t) (V R t)) (Ftup (0:XYZ 3)) none=0 := by
  rw [actual_time_div]
  simp_rw [actual_selfdual R t,gradΦ]
  rw [←smul_sum,actual_magnetic_gauss,smul_zero]

theorem su_trajectory (R t:ℝ) (i:Fin 3):
    (X R t i).trace=0∧(X R t i)ᴴ=X R t i := by
  constructor
  · unfold X Y
    fin_cases i <;> simp [triplet,Matrix.trace,Matrix.diag,Fin.sum_univ_three,d₂] <;> ring
  · unfold X Y
    rw [Matrix.conjTranspose_smul,triplet_hermitian]
    simp [α]

#print axioms actual_magnetic_gauss
#print axioms original_Gauss_zero
#print axioms su_trajectory
end AdS5CFT4.SUSY.PWMM.Instanton
