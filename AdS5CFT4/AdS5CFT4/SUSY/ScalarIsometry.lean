import AdS5CFT4.SUSY.ScalarRotation

/-! # The actual orthogonal six-vector action for scalar fields
The preserved real subspace is not just an invariant set: pulling back
congruence produces an invertible real-linear action on three complex
coordinates, isometric for the six-dimensional Euclidean scalar metric.
No assumption that every SO(6) element has a preimage is used here.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix

def readThree : FourByFour →ₗ[ℝ] Three where
  toFun M := ![M 0 1, M 0 2, M 0 3]
  map_add' M N := by funext a; fin_cases a <;> rfl
  map_smul' c M := by funext a; fin_cases a <;> rfl

theorem read_pack (z : Three) : readThree (pack z) = z := by funext a; fin_cases a <;> rfl

theorem pack_read {M : FourByFour} (h : Reality M) : pack (readThree M) = M := by
  obtain ⟨z,hz⟩ := (reality_iff M).mp h
  change pack z = M at hz
  rw [← hz, read_pack]

def rotateSix (U : RGroup) : Three →ₗ[ℝ] Three :=
  readThree.comp ((LinearMap.mulRight ℝ (U : FourByFour).transpose).comp
    ((LinearMap.mulLeft ℝ (U : FourByFour)).comp scalarEmbedding))

theorem pack_rotate (U : RGroup) (z : Three) :
    pack (rotateSix U z) = transform U (pack z) :=
  pack_read (SU4_preserves_realSix U _ (pack_reality z))

theorem rotateSix_one (z : Three) : rotateSix 1 z = z := by
  apply pack_injective
  rw [pack_rotate]
  change (1 : FourByFour) * pack z * (1 : FourByFour).transpose = pack z
  simp

theorem rotateSix_mul (U V : RGroup) (z : Three) :
    rotateSix (U * V) z = rotateSix U (rotateSix V z) := by
  apply pack_injective
  rw [pack_rotate, pack_rotate, pack_rotate]
  change (((U : FourByFour)*(V : FourByFour))*pack z)*
    ((U : FourByFour)*(V : FourByFour)).transpose = _
  simp [transform, Matrix.transpose_mul, Matrix.mul_assoc]

theorem rotateSix_inv (U : RGroup) (z : Three) : rotateSix U⁻¹ (rotateSix U z) = z := by
  rw [← rotateSix_mul, inv_mul_cancel, rotateSix_one]

theorem pf_pack_metric (z : Three) : (pf (pack z)).re = metric z z := by
  simp [pf, pack, metric, Fin.sum_univ_three, Complex.mul_re, Complex.star_def]

theorem rotateSix_square (U : RGroup) (z : Three) :
    metric (rotateSix U z) (rotateSix U z) = metric z z := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  rw [← pf_pack_metric, pack_rotate, transform_pf _ _ (pack_reality _).1, hd, one_mul,
    pf_pack_metric]

private theorem metric_polarize (x y : Three) :
    metric (x+y) (x+y) = metric x x + 2*metric x y + metric y y := by
  simp [metric, Fin.sum_univ_three, Complex.mul_re, Complex.star_def]
  ring

theorem scalar_metric_invariant (U : RGroup) (x y : Three) :
    metric (rotateSix U x) (rotateSix U y) = metric x y := by
  have h := rotateSix_square U (x+y)
  rw [map_add, metric_polarize, metric_polarize, rotateSix_square, rotateSix_square] at h
  linarith

theorem scalar_metric_positive (z : Three) (hz : z ≠ 0) : 0 < metric z z := by
  have e (a : Fin 3) : (z a * star (z a)).re = Complex.normSq (z a) := by
    simp [Complex.star_def, Complex.mul_conj]
  have h : ∃ a, z a ≠ 0 := by
    by_contra! h; exact hz (funext h)
  obtain ⟨a,ha⟩ := h
  simp only [metric, e]
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _) ⟨a, Finset.mem_univ _, Complex.normSq_pos.mpr ha⟩

#print axioms scalar_metric_invariant
#print axioms scalar_metric_positive
end AdS5CFT4.SUSY.Scalar
