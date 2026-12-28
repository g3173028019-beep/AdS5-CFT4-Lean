import AdS5CFT4.SUSY.RKernel

/-! # Explicit SU(4) lifts of even reflections of the scalar six
For unit real scalar vectors, the product of two chiral Yukawa matrices is
unitary with determinant one. Congruence implements the composition of the
two real line reflections (equivalently of the corresponding hyperplane
reflections, since their two minus signs cancel).
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix

theorem pack_gram (x : Three) : pack x*(pack x)ᴴ = (metric x x : ℂ) • (1 : FourByFour) := by
  apply Matrix.ext; intro i j
  have h := congrFun (congrFun (yukawa_clifford x x) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (1/2 : ℂ) * h

theorem pack_unitary (x : Three) (h : metric x x = 1) :
    pack x ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    change pack x * (pack x)ᴴ = 1
    simpa [h] using pack_gram x)

theorem determinant_pf_skew (M : FourByFour) (hs : M.transpose = -M) : M.det = (pf M)^2 := by
  have sk (i j : Fin 4) : M j i = -M i j := congrFun (congrFun hs i) j
  have diag (i : Fin 4) : M i i = 0 := by linear_combination (1/2 : ℂ) * sk i i
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, pf, diag, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3]
  ring

theorem pf_pack_real (x : Three) : pf (pack x) = (metric x x : ℂ) := by
  apply Complex.ext
  · exact pf_pack_metric x
  · simp [pf, pack, Complex.star_def, Complex.mul_im]; ring

theorem determinant_pack (x : Three) : (pack x).det = (metric x x : ℂ)^2 := by
  rw [determinant_pf_skew _ (pack_reality x).1, pf_pack_real]

def lineReflect (x y : Three) : Three := (2 * metric x y) • x - y

theorem pack_lineReflect (x y : Three) (hx : metric x x = 1) :
    pack (lineReflect x y) = pack x*(pack y)ᴴ*pack x := by
  have hu : (pack x)ᴴ * pack x = 1 := Matrix.mem_unitaryGroup_iff'.mp (pack_unitary x hx)
  have hc := congrArg (fun m : FourByFour ↦ m*pack x) (yukawa_clifford x y)
  change (pack x*(pack y)ᴴ + pack y*(pack x)ᴴ)*pack x = _ at hc
  rw [Matrix.add_mul, Matrix.mul_assoc (pack y), hu, Matrix.mul_one, smul_mul_assoc,
      Matrix.one_mul] at hc
  change scalarEmbedding ((2 * metric x y) • x - y) = _
  rw [map_sub, map_smul]
  change (2 * metric x y) • pack x - pack y = _
  have cast : (2 * metric x y) • pack x = (2 * (metric x y : ℂ)) • pack x := by
    ext i j; simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [cast, ← hc]; abel

/-- A concrete determinant-one element, not an assumed Spin(6) lift. -/
def spinPair (x y : Three) (hx : metric x x = 1) (hy : metric y y = 1) : RGroup :=
  ⟨pack x*(pack y)ᴴ, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    exact (Matrix.unitaryGroup _ _).mul_mem (pack_unitary x hx)
      (show star (pack y) ∈ Matrix.unitaryGroup _ _ from
        Unitary.star_mem (pack_unitary y hy)),
    by simp [Matrix.det_mul, Matrix.det_conjTranspose, determinant_pack, hx, hy]⟩⟩

theorem even_reflection_lift (x y v : Three) (hx : metric x x = 1) (hy : metric y y = 1) :
    rotateSix (spinPair x y hx hy) v = lineReflect x (lineReflect y v) := by
  apply pack_injective
  rw [pack_rotate, pack_lineReflect _ _ hx, pack_lineReflect _ _ hy]
  change (pack x*(pack y)ᴴ) * pack v * (pack x*(pack y)ᴴ).transpose = _
  have hY : (pack y)ᴴ.transpose = -(pack y)ᴴ := by
    rw [← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, (pack_reality y).1,
      Matrix.conjTranspose_neg]
  simp [Matrix.transpose_mul, (pack_reality x).1, hY, Matrix.conjTranspose_mul, Matrix.mul_assoc]

#print axioms even_reflection_lift
end AdS5CFT4.SUSY.Scalar
