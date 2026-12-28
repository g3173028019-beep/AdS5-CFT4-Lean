import AdS5CFT4.SUSY.SixSpace
import Mathlib.Algebra.Ring.Parity

/-! # Lifting all orientation-preserving six-dimensional isometries
Cartan–Dieudonné factors an arbitrary determinant-one Euclidean isometry into
hyperplane reflections. Zero normal vectors are removed; determinant one
forces an even number of genuine reflections; each pair is lifted by the
actual chiral Yukawa matrices. This is a group-level coverage result on real
scalar polarizations. It asserts neither a physical higher-dimensional
spacetime nor an interacting quantum symmetry theorem.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped InnerProductSpace
open Submodule

def orientationDet (g : E6 ≃ₗᵢ[ℝ] E6) : ℝ := LinearMap.det g.toLinearMap

theorem orient_mul (g h : E6 ≃ₗᵢ[ℝ] E6) :
    orientationDet (g*h) = orientationDet g * orientationDet h :=
  LinearMap.det.map_mul _ _

private theorem orient_one : orientationDet 1 = 1 := LinearMap.det.map_one

theorem mirror_unit_det (x : E6) (hx : ‖x‖ = 1) : orientationDet (mirror x) = -1 := by
  have h0 : x ≠ 0 := by intro hz; simp [hz] at hx
  change LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap = _
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton h0]
  norm_num

private theorem normalized (v : E6) (hv : v ≠ 0) :
    ∃ u : E6, ‖u‖ = 1 ∧ mirror u = mirror v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, hn]
  · exact congrArg (fun S : Submodule ℝ E6 ↦ Sᗮ.reflection)
      (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) v)

private theorem mirror_zero : mirror (0 : E6) = 1 := by
  apply LinearIsometryEquiv.ext; intro w
  apply Submodule.reflection_mem_subspace_eq_self
  simp

private theorem normalized_list (l : List E6) :
    ∃ k : List E6, (∀ x ∈ k, ‖x‖ = 1) ∧ (k.map mirror).prod = (l.map mirror).prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v vs ih =>
    obtain ⟨k,hk,he⟩ := ih
    by_cases hz : v = 0
    · exact ⟨k, hk, by rw [hz, List.map_cons, List.prod_cons, mirror_zero, one_mul, he]⟩
    · obtain ⟨u,hu,hm⟩ := normalized v hz
      refine ⟨u::k, ?_, ?_⟩
      · simpa using And.intro hu hk
      · simp [hm, he]

private theorem orient_list (l : List E6) (h : ∀ x ∈ l, ‖x‖ = 1) :
    orientationDet (l.map mirror).prod = (-1:ℝ)^l.length := by
  induction l with
  | nil => exact orient_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, orient_mul]
    rw [mirror_unit_det _ (h x (by simp)), ih (fun y hy ↦ h y (by simp [hy])), pow_succ, mul_comm]

private theorem unit_even_lift : ∀ l : List E6, (∀ x ∈ l, ‖x‖=1) → Even l.length →
    ∃ U : RGroup, spinIsometry U = (l.map mirror).prod
  | [], _, _ => ⟨1, spinIsometry_one⟩
  | [x], _, h => by
    obtain ⟨k,hk⟩ := h
    change 1 = k+k at hk
    omega
  | x::y::l, hu, h => by
    obtain ⟨P,hP⟩ := unit_mirror_pair x y (hu x (by simp)) (hu y (by simp))
    have hl : Even l.length := by
      obtain ⟨k,hk⟩ := h
      change l.length+1+1=k+k at hk
      exact ⟨k-1, by omega⟩
    obtain ⟨Q,hQ⟩ := unit_even_lift l (fun z hz ↦ hu z (by simp [hz])) hl
    exact ⟨P*Q, by rw [spinIsometry_mul,hP,hQ]; simp [mul_assoc]⟩

theorem orientation_sign (φ : E6 ≃ₗᵢ[ℝ] E6) : orientationDet φ = 1 ∨ orientationDet φ = -1 := by
  obtain ⟨l, _, hL⟩ := φ.reflections_generate_dim
  change φ = (l.map mirror).prod at hL
  obtain ⟨k,hk,hE⟩ := normalized_list l
  rw [hL, ← hE, orient_list k hk]
  by_cases he : Even k.length
  · exact Or.inl (he.neg_one_pow)
  · exact Or.inr ((Nat.not_even_iff_odd.mp he).neg_one_pow)

/-- Every element of SO(6) on the physical real scalar space is reached. -/
theorem covers_special_orthogonal (φ : E6 ≃ₗᵢ[ℝ] E6) (hφ : orientationDet φ = 1) :
    ∃ U : RGroup, spinIsometry U = φ := by
  obtain ⟨l, _, hL⟩ := φ.reflections_generate_dim
  change φ = (l.map mirror).prod at hL
  obtain ⟨k,hk,hE⟩ := normalized_list l
  have hO := orient_list k hk
  have hEven : Even k.length := (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp
    (by rw [← hO, hE, ← hL, hφ])
  obtain ⟨U,hU⟩ := unit_even_lift k hk hEven
  exact ⟨U,hU.trans (hE.trans hL.symm)⟩

#print axioms covers_special_orthogonal
end AdS5CFT4.SUSY.Scalar
