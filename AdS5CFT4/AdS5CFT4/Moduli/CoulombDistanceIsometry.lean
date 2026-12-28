import AdS5CFT4.Moduli.CoulombDistanceGram
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Exact congruence of labelled vacua from W mass distances,
including collisions and lower-dimensional affine strata. The
extension from the actual displacement span is an isometry of the
whole Euclidean six-dimensional scalar space. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce
open Finset
open scoped InnerProductSpace BigOperators
variable {N:ℕ}

def coeffMap (u:Fin N→D3Transverse):(Fin N→ℝ) →ₗ[ℝ] D3Transverse where
  toFun c:=∑i,c i • u i
  map_add' a b:=by simp [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c a:=by simp [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]

theorem coeff_single (u:Fin N→D3Transverse)(i:Fin N):
    coeffMap u ((fun j=>if j=i then (1:ℝ) else 0))=u i:=by
  change (∑j,(if j=i then (1:ℝ) else 0) • u j)=u i
  rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem coeff_norm_equal (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ)(c:Fin N→ℝ):
    ‖coeffMap u c‖=‖coeffMap v c‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  change ⟪∑i,c i • u i,∑i,c i • u i⟫_ℝ=⟪∑i,c i • v i,∑i,c i • v i⟫_ℝ
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

theorem coeff_ker_equal (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ):
    LinearMap.ker (coeffMap u)=LinearMap.ker (coeffMap v):=by
  ext c
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  calc
    _ ↔ ‖coeffMap u c‖=0 := norm_eq_zero.symm
    _ ↔ ‖coeffMap v c‖=0 := by rw [coeff_norm_equal u v h c]
    _ ↔ _ := norm_eq_zero

def spanMap (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ):
    LinearMap.range (coeffMap u) →ₗ[ℝ] D3Transverse:=
  ((LinearMap.ker (coeffMap u)).liftQ (coeffMap v) (le_of_eq (coeff_ker_equal u v h))).comp
    (coeffMap u).quotKerEquivRange.symm.toLinearMap

theorem spanMap_image (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ)(c:Fin N→ℝ):
    spanMap u v h ⟨coeffMap u c,LinearMap.mem_range_self _ _⟩=coeffMap v c:=by
  simp [spanMap]

def spanIsometry (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ):
    LinearMap.range (coeffMap u) →ₗᵢ[ℝ] D3Transverse where
  toLinearMap:=spanMap u v h
  norm_map' z:=by
    obtain ⟨x,c,rfl⟩:=z
    change ‖spanMap u v h ⟨coeffMap u c,_⟩‖=‖coeffMap u c‖
    rw [spanMap_image,coeff_norm_equal u v h]

theorem actual_isometry (u v:Fin N→D3Transverse)
    (h:∀ a b,⟪u a,u b⟫_ℝ=⟪v a,v b⟫_ℝ):
    ∃ O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse,∀ i,O (u i)=v i:=by
  let S:=spanIsometry u v h
  let T:=S.extend
  let O:=T.toLinearIsometryEquiv rfl
  refine ⟨O,?_⟩
  intro i
  let c:=(fun j:Fin N=>if j=i then (1:ℝ) else 0)
  let z:LinearMap.range (coeffMap u):=⟨coeffMap u c,LinearMap.mem_range_self _ _⟩
  have E:(z:D3Transverse)=u i:=coeff_single u i
  change T (u i)=v i
  rw [←E,LinearIsometry.extend_apply]
  change spanMap u v h z=v i
  rw [show z=⟨coeffMap u c,LinearMap.mem_range_self _ _⟩ from rfl,spanMap_image,coeff_single]

theorem labeled_mass_recovers_vacuum {g:ℝ}(gp:0<g)(x y:Positions N)(o:Fin N)
    (h:∀ a b,physicalMass g x a b=physicalMass g y a b):
    ∃ O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse,∀ a,
      point y a=point y o+O (point x a-point x o):=by
  obtain ⟨O,H⟩:=actual_isometry (centered x o) (centered y o) (grams_equal gp x y o h)
  refine ⟨O,fun a=>?_⟩
  have E:O (point x a-point x o)=point y a-point y o:=H a
  rw [E]
  abel

#print axioms actual_isometry
#print axioms labeled_mass_recovers_vacuum
end AdS5CFT4.Moduli.DistanceGeometry
