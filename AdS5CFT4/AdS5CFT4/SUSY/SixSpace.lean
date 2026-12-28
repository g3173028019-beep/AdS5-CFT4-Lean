import AdS5CFT4.SUSY.ScalarRotor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # From scalar congruence matrices to genuine real Euclidean isometries
Three complex coordinates carry the usual **real** Euclidean Hilbert metric,
not the sup norm on plain product functions. This is the carrier for the
orthogonal group, with the six real axes entirely internal.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped InnerProductSpace
open Submodule

abbrev E6 := EuclideanSpace ℂ (Fin 3)
def coords : E6 ≃ₗ[ℝ] Three := WithLp.linearEquiv 2 ℝ _

theorem real_inner_metric (x y : E6) : inner ℝ x y = metric (coords x) (coords y) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (x i * star (y i)).re
  rw [real_inner_comm]
  rfl

theorem metric_norm_sq (x : E6) : metric (coords x) (coords x) = ‖x‖^2 := by
  rw [← real_inner_metric, real_inner_self_eq_norm_sq]

def vectorEquiv (U : RGroup) : Three ≃ₗ[ℝ] Three :=
  LinearEquiv.ofLinearMap (rotateSix U) (rotateSix U⁻¹)
    (by apply LinearMap.ext; intro z; change rotateSix U (rotateSix U⁻¹ z) = z
        rw [← rotateSix_mul, mul_inv_cancel, rotateSix_one])
    (by apply LinearMap.ext; intro z; exact rotateSix_inv U z)

def hilbertEquiv (U : RGroup) : E6 ≃ₗ[ℝ] E6 :=
  coords.trans ((vectorEquiv U).trans coords.symm)

theorem hilbert_apply (U : RGroup) (z : E6) :
    coords (hilbertEquiv U z) = rotateSix U (coords z) := by
  change coords (coords.symm _) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

def spinIsometry (U : RGroup) : E6 ≃ₗᵢ[ℝ] E6 :=
  (hilbertEquiv U).isometryOfInner (fun x y ↦ by
    rw [real_inner_metric, real_inner_metric, hilbert_apply, hilbert_apply,
      scalar_metric_invariant])

@[simp] theorem spinIsometry_apply (U : RGroup) (z : E6) :
    coords (spinIsometry U z) = rotateSix U (coords z) := hilbert_apply _ _

theorem spinIsometry_one : spinIsometry 1 = 1 := by
  apply LinearIsometryEquiv.ext; intro z
  apply coords.injective
  exact (spinIsometry_apply _ _).trans (rotateSix_one _)

theorem spinIsometry_mul (U V : RGroup) : spinIsometry (U * V) = spinIsometry U * spinIsometry V := by
  apply LinearIsometryEquiv.ext; intro z; apply coords.injective
  change coords (spinIsometry (U*V) z) = coords (spinIsometry U (spinIsometry V z))
  rw [spinIsometry_apply, spinIsometry_apply, spinIsometry_apply, rotateSix_mul]

def spinRepresentation : RGroup →* (E6 ≃ₗᵢ[ℝ] E6) where
  toFun := spinIsometry
  map_one' := spinIsometry_one
  map_mul' := spinIsometry_mul

def mirror (v : E6) : E6 ≃ₗᵢ[ℝ] E6 := (ℝ ∙ v)ᗮ.reflection

theorem unit_mirror (u v : E6) (hu : ‖u‖ = 1) :
    coords (mirror u v) = -lineReflect (coords u) (coords v) := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
  simp [lineReflect, real_inner_metric]
  funext i
  simp [Pi.smul_apply, Complex.real_smul]
  ring

theorem unit_mirror_pair (x y : E6) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : RGroup, spinIsometry U = mirror x * mirror y := by
  have xunit : metric (coords x) (coords x) = 1 := by rw [metric_norm_sq,hx]; norm_num
  have yunit : metric (coords y) (coords y) = 1 := by rw [metric_norm_sq,hy]; norm_num
  refine ⟨spinPair (coords x) (coords y) xunit yunit, ?_⟩
  apply LinearIsometryEquiv.ext; intro z; apply coords.injective
  change _ = coords (mirror x (mirror y z))
  rw [spinIsometry_apply, even_reflection_lift, unit_mirror x (mirror y z) hx, unit_mirror y z hy]
  have hneg (a b : Three) : metric a (-b) = -metric a b := by
    simp [metric, Fin.sum_univ_three]; ring
  have hline (a b : Three) : lineReflect a (-b) = -lineReflect a b := by
    unfold lineReflect
    rw [hneg]
    simp only [mul_neg, neg_smul, sub_neg_eq_add, neg_sub]
    abel
  rw [hline, neg_neg]

#print axioms spinRepresentation
#print axioms unit_mirror_pair
end AdS5CFT4.SUSY.Scalar
