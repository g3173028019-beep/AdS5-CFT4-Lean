import AdS5CFT4.SUSY.ScalarIsometry

/-! # Complexification of the real scalar multiplet
Every complex skew four-tensor is uniquely a real scalar tensor plus i times
another real scalar tensor. Thus passing from real scalar fields to the
complex two-index sector imposes precisely the intended complexification.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar

def complementRow (M : FourByFour) : Three := ![star (M 2 3), -star (M 1 3), star (M 1 2)]
def realCoordinates (M : FourByFour) : Three := fun a ↦ (readThree M a + complementRow M a) / 2
def imagCoordinates (M : FourByFour) : Three :=
  fun a ↦ (-Complex.I / 2) * (readThree M a - complementRow M a)

def combine (x y : Three) : FourByFour := pack x + Complex.I • pack y

theorem coordinate_inverse (x y : Three) :
    realCoordinates (combine x y) = x ∧ imagCoordinates (combine x y) = y := by
  constructor <;> funext a <;> fin_cases a <;> apply Complex.ext <;>
    simp [combine, realCoordinates, imagCoordinates, readThree, complementRow, pack,
      Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

theorem combine_skew (x y : Three) : (combine x y).transpose = -combine x y := by
  simp [combine, Matrix.transpose_add, Matrix.transpose_smul, (pack_reality _).1, add_comm]

theorem skew_reconstruct {M : FourByFour} (h : M.transpose = -M) :
    combine (realCoordinates M) (imagCoordinates M) = M := by
  have sk (i j : Fin 4) : M j i = -M i j := congrFun (congrFun h i) j
  have diag (i : Fin 4) : M i i = 0 := by linear_combination (1/2 : ℂ) * sk i i
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [combine, realCoordinates, imagCoordinates, readThree, complementRow, pack,
      Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.mul_im,
      diag, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3] <;> ring

theorem skew_complexification {M : FourByFour} (h : M.transpose = -M) :
    ∃! xy : Three × Three, combine xy.1 xy.2 = M := by
  refine ⟨(realCoordinates M, imagCoordinates M), skew_reconstruct h, ?_⟩
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := coordinate_inverse x y
  rw [hxy] at hx hy
  exact Prod.ext hx.symm hy.symm

#print axioms skew_complexification
end AdS5CFT4.SUSY.Scalar
