import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Selected twist-eight spin-zero unitarity sewing.
The original six tree moments and GFF inverse Gram are
the previously verified HiddenTenTwistEightUnmix inputs.
They are explicit here to avoid reviving its 65-leaf old closure.
No inference about a complete one-loop correlator is made. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.EightLoop
open Matrix Finset
abbrev Mat:=Matrix (Fin 3) (Fin 3) ℝ

def tree:Mat:=!![-1/49,1/7,-4/21;1/7,-47/42,11/7;-4/21,11/7,-52/21]
def gram:Mat:=diagonal ![1/882,1/63,2/105]
def inverseGram:Mat:=diagonal ![882,63,105/2]
def cut:Mat:=(1/2:ℝ)•(tree*inverseGram*tree)

theorem gram_inverse:gram*inverseGram=1 ∧ inverseGram*gram=1:=by
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
  norm_num [gram,inverseGram,Matrix.mul_apply,Fin.sum_univ_succ]
theorem measured_all_six:
 cut=!![523/294,-397/28,127/6;-397/28,6343/56,-4747/28;127/6,-4747/28,10699/42]:=by
 ext i j
 simp only [cut,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_succ]
 fin_cases i <;>fin_cases j <;>norm_num [tree,inverseGram]
theorem true_symmetric:tree.transpose=tree:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [tree]

/-- The full mixed cut, with the normalization restored to any
independently proved historical tree matrix and disconnected Gram. -/
theorem physical_inputs(M Gi:Mat)(hM:M=tree)(hG:Gi=inverseGram):
 (1/2:ℝ)•(M*Gi*M)=
 !![523/294,-397/28,127/6;-397/28,6343/56,-4747/28;127/6,-4747/28,10699/42]:=by
 rw [hM,hG,←cut,measured_all_six]

theorem true_nonzero_det:cut.det=125/1176:=by
 rw [measured_all_six]
 norm_num [Matrix.det_fin_three]

theorem independent_2222_check:cut 0 0=523/294:=by rw [measured_all_six];rfl
theorem charge_three_diagonal:cut 1 1=6343/56:=by rw [measured_all_six];rfl
theorem charge_four_diagonal:cut 2 2=10699/42:=by rw [measured_all_six];rfl

#print axioms measured_all_six
#print axioms physical_inputs
#print axioms true_nonzero_det
end AdS5CFT4.Protected.HiddenTen.EightLoop
