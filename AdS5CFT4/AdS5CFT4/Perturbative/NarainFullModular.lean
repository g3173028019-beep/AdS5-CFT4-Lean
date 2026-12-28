import AdS5CFT4.Perturbative.NarainPartition
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! Actual SL(2,Z) action on the upper-half-plane modulus,
not only a comparison of abstract variable substitutions.
Generator covariance proven from Gaussian reindexings and eta
combines using Mathlib's checked generator theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open scoped UpperHalfPlane MatrixGroups Modular
open Matrix

theorem actual_S_invariance{k:ℝ}(hk:0<k)(τ:ℍ):
    compactZ k ((ModularGroup.S • τ:ℍ):ℂ)=compactZ k (τ:ℂ):=by
  rw [UpperHalfPlane.modular_S_smul]
  simpa only [UpperHalfPlane.coe_mk,GSO.Sarg,neg_div,one_div,inv_neg] using compact_S hk τ.im_pos

theorem actual_T_invariance{k:ℝ}(hk:0<k)(τ:ℍ):
    compactZ k ((ModularGroup.T • τ:ℍ):ℂ)=compactZ k (τ:ℂ):=by
  rw [UpperHalfPlane.modular_T_smul]
  simpa [add_comm] using compact_T hk τ.im_pos

theorem full_modular_invariance{k:ℝ}(hk:0<k)(g:SL(2,ℤ))(τ:ℍ):
    compactZ k ((g • τ:ℍ):ℂ)=compactZ k (τ:ℂ):=by
  have H:g∈Subgroup.closure ({ModularGroup.S,ModularGroup.T}:Set SL(2,ℤ)):=by
    simp [SpecialLinearGroup.SL2Z_generators]
  revert τ
  induction H using Subgroup.closure_induction with
  | mem a ha =>
    intro τ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact actual_S_invariance hk τ
    · exact actual_T_invariance hk τ
  | one => intro τ;simp
  | mul a b ha hb iha ihb =>
    intro τ
    rw [mul_smul,iha,ihb]
  | inv a ha iha=>
    intro τ
    have E:=iha (a⁻¹ • τ)
    simpa using E.symm

#print axioms full_modular_invariance
end AdS5CFT4.Perturbative.Narain
