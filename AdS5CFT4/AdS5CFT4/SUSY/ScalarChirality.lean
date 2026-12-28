import AdS5CFT4.SUSY.ScalarCover

/-! # A six-gamma chirality trace distinguishes proper from improper rotations
Congruence conjugates every chiral two-gamma block by U. The ordered trace
of three blocks is invariant; on a fixed orthonormal real six-frame it is
4i, so a mirror flipping just its first real axis cannot be an SU(4) action.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix

def block (x y : Three) : FourByFour := pack x*(pack y)ᴴ
def chiralTrace (a b c d e f : Three) : ℂ :=
  (block a b * block c d * block e f).trace

theorem block_covariant (U : RGroup) (x y : Three) :
    block (rotateSix U x) (rotateSix U y) = (U : FourByFour)*block x y*(U : FourByFour)ᴴ := by
  let A : FourByFour := U
  have hu : A ∈ Matrix.unitaryGroup (Fin 4) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have hT : A.transpose*A.transposeᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hu)
  rw [block, pack_rotate, pack_rotate]
  change (A*pack x*A.transpose)*(A*pack y*A.transpose)ᴴ = A*(pack x*(pack y)ᴴ)*Aᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = A * pack x * (A.transpose*A.transposeᴴ) * (pack y)ᴴ * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem chiralTrace_invariant (U : RGroup) (a b c d e f : Three) :
    chiralTrace (rotateSix U a) (rotateSix U b) (rotateSix U c) (rotateSix U d)
      (rotateSix U e) (rotateSix U f) = chiralTrace a b c d e f := by
  let A : FourByFour := U
  have hu : A ∈ Matrix.unitaryGroup (Fin 4) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have hU : Aᴴ*A = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  simp only [chiralTrace, block_covariant]
  change ((A*block a b*Aᴴ)*(A*block c d*Aᴴ)*(A*block e f*Aᴴ)).trace = _
  calc
    _ = ((A*((block a b)*(Aᴴ*A)*(block c d)*(Aᴴ*A)*(block e f)))*Aᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

def realAxis (a : Fin 3) : Three := Pi.single a 1
def imagAxis (a : Fin 3) : Three := Complex.I • realAxis a
private def chiralsign (a : Fin 3) (i : Fin 4) : ℂ :=
  if i=0 ∨ i.val=a.val+1 then -Complex.I else Complex.I

private theorem basis_block (a : Fin 3) :
    block (realAxis a) (imagAxis a) = Matrix.diagonal (chiralsign a) := by
  apply Matrix.ext; intro i j
  simp only [block, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
    Matrix.diagonal_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [chiralsign, realAxis, imagAxis, pack, Pi.single_apply, Complex.star_def]

theorem chiralTrace_frame :
    chiralTrace (realAxis 0) (imagAxis 0) (realAxis 1) (imagAxis 1) (realAxis 2) (imagAxis 2)
      = 4*Complex.I := by
  simp only [chiralTrace, basis_block, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four]
  norm_num [chiralsign, Complex.I_mul_I]
  ring_nf

def referenceNormal : E6 := coords.symm (realAxis 0)

theorem reference_unit : ‖referenceNormal‖ = 1 := by
  have h := metric_norm_sq referenceNormal
  have hn : 0 ≤ ‖referenceNormal‖ := norm_nonneg _
  have hc : coords referenceNormal = realAxis 0 := coords.apply_symm_apply _
  rw [hc] at h
  norm_num [realAxis, metric, Fin.sum_univ_three, Pi.single_apply, Complex.star_def] at h
  nlinarith

private theorem real_reflect (k : Fin 3) : -lineReflect (realAxis 0) (realAxis k) =
    if k = 0 then -realAxis k else realAxis k := by
  fin_cases k <;> funext j <;> fin_cases j <;>
    norm_num [lineReflect, realAxis, metric, Fin.sum_univ_three, Pi.single_apply,
      Complex.real_smul, Complex.star_def]

private theorem imag_reflect (k : Fin 3) : -lineReflect (realAxis 0) (imagAxis k) = imagAxis k := by
  fin_cases k <;> funext j <;> fin_cases j <;>
    norm_num [lineReflect, realAxis, imagAxis, metric, Fin.sum_univ_three, Pi.single_apply,
      Complex.real_smul, Complex.star_def]

theorem reference_mirror_not_image (U : RGroup) : spinIsometry U ≠ mirror referenceNormal := by
  intro h
  have hact (z : Three) : rotateSix U z = -lineReflect (realAxis 0) z := by
    have hp := congrArg (fun g : E6 ≃ₗᵢ[ℝ] E6 ↦ coords (g (coords.symm z))) h
    change coords (spinIsometry U (coords.symm z)) = coords (mirror referenceNormal (coords.symm z)) at hp
    rw [spinIsometry_apply, unit_mirror referenceNormal (coords.symm z) reference_unit] at hp
    simpa only [referenceNormal, LinearEquiv.apply_symm_apply] using hp
  have hf := chiralTrace_invariant U (realAxis 0) (imagAxis 0) (realAxis 1)
    (imagAxis 1) (realAxis 2) (imagAxis 2)
  simp only [hact,real_reflect,imag_reflect] at hf
  norm_num only [ite_true, ite_false, Fin.reduceEq] at hf
  have hneg (a b c d e f : Three) :
      chiralTrace (-a) b c d e f = -chiralTrace a b c d e f := by
    have et : pack (-a) = -pack a := scalarEmbedding.map_neg _
    simp [chiralTrace, block, et, Matrix.trace_neg]
  rw [hneg, chiralTrace_frame] at hf
  have hi := congrArg Complex.im hf
  norm_num [Complex.mul_im] at hi

#print axioms chiralTrace_frame
#print axioms reference_mirror_not_image
end AdS5CFT4.SUSY.Scalar
