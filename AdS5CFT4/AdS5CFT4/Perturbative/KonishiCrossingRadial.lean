import AdS5CFT4.Perturbative.KonishiCrossingWick
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Actual symmetric two-state radial dilatation problem after the
measured Gram reduction (Korchemsky arXiv:1512.05362 §2–4).
Only the selected near-degenerate isolated subspace is retained.
The mixed log coefficient must first be read in a unit Gram basis.
No new assumptions about the rest of the spectrum are introduced. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Matrix
open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def block (d b : ℝ) : Mat := !![d,b; b,-d]
def radius (d b : ℝ) := sqrt (d^2+b^2)
def H (m d b : ℝ) : Mat := m • (1:Mat)+block d b

theorem radius_pos (d b : ℝ) (B : b≠0) : 0<radius d b := by
  unfold radius
  exact sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero B))
theorem radius_sq (d b : ℝ) : radius d b^2=d^2+b^2:=Real.sq_sqrt (by positivity)

theorem block_sq (d b : ℝ) : block d b*block d b=radius d b^2 • (1:Mat) := by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [block,Matrix.mul_apply,Fin.sum_univ_two,radius_sq,Matrix.one_apply] <;>ring

def unit (d b : ℝ) : Mat := (radius d b)⁻¹ • block d b
def pPlus (d b : ℝ) : Mat := (1/2:ℝ) • (1+unit d b)
def pMinus (d b : ℝ) : Mat := (1/2:ℝ) • (1-unit d b)

theorem unit_sq (d b : ℝ) (B:b≠0) : unit d b*unit d b=1:=by
  have R:radius d b≠0:=(radius_pos d b B).ne'
  unfold unit
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,block_sq]
  rw [show (radius d b)⁻¹*((radius d b)⁻¹*radius d b^2)=1 by field_simp [R],one_smul]

theorem block_eq_unit (d b : ℝ) (B:b≠0):block d b=radius d b • unit d b:=by
  unfold unit
  rw [smul_smul,mul_inv_cancel₀ (radius_pos d b B).ne',one_smul]

theorem exact_projector_sum (d b : ℝ) : pPlus d b+pMinus d b=1 := by
  unfold pPlus pMinus
  module

theorem exact_projector_idempotents (d b : ℝ) (B : b≠0) :
    pPlus d b*pPlus d b=pPlus d b ∧ pMinus d b*pMinus d b=pMinus d b ∧
    pPlus d b*pMinus d b=0 := by
  unfold pPlus pMinus
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_one,unit_sq d b B,smul_smul]
  constructor
  · module
  · constructor <;>module

theorem actual_projector_eigen (m d b : ℝ) (B : b≠0) :
    H m d b*pPlus d b=(m+radius d b) • pPlus d b ∧
    H m d b*pMinus d b=(m-radius d b) • pMinus d b := by
  unfold H pPlus pMinus
  rw [block_eq_unit d b B]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_one,unit_sq d b B,smul_smul]
  constructor <;>module

theorem actual_gap (m d b : ℝ) : 2*|b|≤(m+radius d b)-(m-radius d b) := by
  have P : |b|≤radius d b:=by
    have P:0≤radius d b:=sqrt_nonneg _
    rw [←sq_le_sq₀ (abs_nonneg _) P,sq_abs,radius_sq]
    nlinarith
  linarith

theorem actual_projector_weight (d b : ℝ) :
    pPlus d b 0 0=(1+d/radius d b)/2 ∧ pMinus d b 0 0=(1-d/radius d b)/2 := by
  simp [pPlus,pMinus,unit,block,Matrix.one_apply]
  constructor <;>ring

theorem actual_weights_positive (d b : ℝ) (B : b≠0) :
    0<pPlus d b 0 0 ∧ 0<pMinus d b 0 0 := by
  have R:=radius_pos d b B
  have Q:|d|<radius d b:=by
    rw [←sq_lt_sq₀ (abs_nonneg _) R.le,sq_abs,radius_sq]
    nlinarith [sq_pos_of_ne_zero B]
  obtain ⟨A,C⟩ := actual_projector_weight d b
  rw [A,C]
  constructor
  · have V : -1<d/radius d b := (lt_div_iff₀ R).mpr (by linarith [(abs_lt.mp Q).1])
    linarith
  · have V : d/radius d b<1 := (div_lt_iff₀ R).mpr (by linarith [(abs_lt.mp Q).2])
    linarith

theorem actual_equal_resonance (m b : ℝ) (B : b≠0) :
    pPlus 0 b 0 0=1/2 ∧ pMinus 0 b 0 0=1/2 ∧
    (m+radius 0 b)-(m-radius 0 b)=2*|b| := by
  obtain ⟨A,C⟩ := actual_projector_weight 0 b
  rw [A,C]
  simp [radius,Real.sqrt_sq_eq_abs]
  ring

#print axioms exact_projector_idempotents
#print axioms actual_projector_eigen
#print axioms actual_weights_positive
#print axioms actual_equal_resonance
end AdS5CFT4.Perturbative.KonishiCrossing
