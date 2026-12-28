import AdS5CFT4.SUSY.SuperProjective
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Poincaré Q and conformal S inside the real supertwistor algebra

Each is a real sixteen-dimensional space of charges: complex two-spinor ×
four internal labels. The brackets below are of *real* combinations of a
charge and its conjugate, not of two holomorphic supercharges. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix
open SharedGrading
abbrev Half := Matrix S2 F4 ℂ
def qRows (u : Half) : SpinFlavor := Matrix.fromRows u 0
def sRows (u : Half) : SpinFlavor := Matrix.fromRows 0 u
def pTw (p : Bispinor) : TMat := Matrix.fromBlocks 0 (Complex.I • p) 0 0
def kTw (p : Bispinor) : TMat := Matrix.fromBlocks 0 0 (Complex.I • p) 0
def diagTw (a : Bispinor) : TMat := Matrix.fromBlocks a 0 0 (-aᴴ)
def dTw : TMat := diagTw ((1/2:ℂ) • (1:Bispinor))

theorem half_dimension : Module.finrank ℝ Half=16 := by
  calc
    _ = Fintype.card S2 * Fintype.card F4 * Module.finrank ℝ ℂ := Module.finrank_matrix ℝ ℂ S2 F4
    _ = 16 := by norm_num [S2,F4]

theorem odd_split (B : SpinFlavor) :
    B=qRows (fun i j ↦ B (.inl i) j) + sRows (fun i j ↦ B (.inr i) j) := by
  ext (i|i) j <;> simp [qRows,sRows,Matrix.fromRows,Sum.elim]

private theorem middle_qs (u v : Half) :
    oddTop (qRows u) (sRows v)=diagTw (Complex.I • (u*vᴴ)) ∧
    oddBottom (qRows u) (sRows v)=Complex.I • (uᴴ*v+vᴴ*u) := by
  constructor <;> simp [qRows,sRows,H,oddTop,oddBottom,diagTw,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromRows_mul_fromCols,Matrix.fromCols_mul_fromRows,Matrix.fromBlocks_add,
    Matrix.fromBlocks_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Complex.star_def]
  ext (i|i) (j|j) <;> simp [Matrix.fromRows,Matrix.fromCols,Sum.elim]

theorem q_q (u v : Half) :
    superBracket true true (oddM (qRows u)) (oddM (qRows v)) =
      evenM (pTw (u*vᴴ+v*uᴴ)) 0 := by
  rw [odd_odd]
  simp [qRows,pTw,H,oddTop,oddBottom,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromRows_mul_fromCols,Matrix.fromCols_mul_fromRows,Matrix.fromBlocks_add,
    Matrix.fromBlocks_smul]
  congr 1; ext (i|i) (j|j) <;> simp [Matrix.fromRows,Matrix.fromCols,Sum.elim]

theorem s_s (u v : Half) :
    superBracket true true (oddM (sRows u)) (oddM (sRows v)) =
      evenM (kTw (u*vᴴ+v*uᴴ)) 0 := by
  rw [odd_odd]
  simp [sRows,kTw,H,oddTop,oddBottom,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromRows_mul_fromCols,Matrix.fromCols_mul_fromRows,Matrix.fromBlocks_add,
    Matrix.fromBlocks_smul]
  congr 1; ext (i|i) (j|j) <;> simp [Matrix.fromRows,Matrix.fromCols,Sum.elim]

/-- The mixed Q,S anticommutator contains *both* a conformal block and the
R-symmetry block, not a translation. The common imaginary trace is removed
by `projective_classes_equal`. -/
theorem q_s (u v : Half) :
    superBracket true true (oddM (qRows u)) (oddM (sRows v)) =
      evenM (diagTw (Complex.I • (u*vᴴ))) (Complex.I • (uᴴ*v+vᴴ*u)) := by
  rw [odd_odd,(middle_qs u v).1,(middle_qs u v).2]

def tagged (u : Weyl) (a : F4) : Half := fun i j ↦ if j=a then u i else 0

theorem tagged_product (u v : Weyl) (a b : F4) :
    tagged u a * (tagged v b)ᴴ =
      if a=b then Matrix.vecMulVec u (fun j ↦ star (v j)) else 0 := by
  classical
  ext i j
  by_cases e : a=b
  · subst b; simp [tagged,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply]
  · simp [tagged,Matrix.mul_apply,Matrix.conjTranspose_apply,e,Ne.symm e]

/-- Squaring one actual real Q obtains the translation along the previously
constructed real null momentum. The factor two is real charge plus conjugate. -/
theorem real_q_square (u : Weyl) (a : F4) :
    superBracket true true (oddM (qRows (tagged u a))) (oddM (qRows (tagged u a))) =
      evenM (pTw (pauli (realMomentum u)+pauli (realMomentum u))) 0 := by
  rw [q_q,tagged_product]; simp [realMomentum_pauli]

theorem distinct_flavors_no_translation (u v : Weyl) {a b : F4} (e : a≠b) :
    superBracket true true (oddM (qRows (tagged u a))) (oddM (qRows (tagged v b))) = 0 := by
  rw [q_q,tagged_product,tagged_product]
  simp [e,Ne.symm e,pTw,evenM]

#print axioms q_q
#print axioms q_s
#print axioms real_q_square
end AdS5CFT4.SUSY.Super
