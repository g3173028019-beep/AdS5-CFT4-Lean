import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Controlled weak-coupling / long-log crossover

The finite generator after subtracting the common bare dimension
is assumed to be g H + g² R(g), with R bounded on the positive
small-coupling side. This encodes an explicit physical local RG
and higher-loop error hypothesis, not an assertion about its
derivation in the full interacting CFT. No commutation between
H and R is assumed. The true ordinary matrix exponential proves
the scaling limit at fixed τ=g log-distance.
-/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteRadial
open Matrix NormedSpace Filter Set
open scoped Topology Matrix.Norms.Operator

section General
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][NormedAlgebra ℚ A][CompleteSpace A]

def generator (H:A)(R:ℝ→A)(g:ℝ):A:=g • H+g^2 • R g

def evolutionMatrix (H:A)(R:ℝ→A)(τ g:ℝ):A:=
  exp (-(τ/g) • generator H R g)

lemma actual_scaling_parameter (H:A)(R:ℝ→A)(τ g:ℝ)(h:g≠0):
    -(τ/g) • generator H R g = -τ • (H+g • R g) := by
  unfold generator
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul]
  congr 1 <;>field_simp [h] <;>ring

theorem actual_norm_remainder (R:ℝ→A)(C:ℝ)
    (h:∀ᶠ g in 𝓝[>] (0:ℝ),‖R g‖≤C):
    Tendsto (fun g:ℝ=>g • R g) (𝓝[>] (0:ℝ)) (𝓝 (0:A)) := by
  have L:Tendsto (fun g:ℝ=>|g| * C) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have A: Tendsto abs (𝓝[>] (0:ℝ)) (𝓝 (abs (0:ℝ))) :=
      continuous_abs.continuousAt.continuousWithinAt
    simpa using A.mul_const C
  apply squeeze_zero_norm' _ L
  filter_upwards [h] with g hg
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)

theorem controlled_long_log (H:A)(R:ℝ→A)(C τ:ℝ)
    (h:∀ᶠ g in 𝓝[>] (0:ℝ),‖R g‖≤C):
    Tendsto (evolutionMatrix H R τ) (𝓝[>] (0:ℝ)) (𝓝 (exp (-τ • H))) := by
  have hr:=actual_norm_remainder R C h
  have B:Tendsto (fun g:ℝ=>H+g • R g) (𝓝[>] (0:ℝ)) (𝓝 H):=by
    simpa using tendsto_const_nhds.add hr
  have T:Tendsto (fun g:ℝ=> -τ • (H+g • R g)) (𝓝[>] (0:ℝ)) (𝓝 (-τ • H)):=
    B.const_smul _
  apply T.exp.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hp:0<g:=hg
  unfold evolutionMatrix
  rw [actual_scaling_parameter H R τ g hp.ne']

end General

variable {d:ℕ}
abbrev M (d:ℕ):=Matrix (Fin d) (Fin d) ℝ

def measured (G A:M d)(v:Fin d→ℝ):ℝ:=dotProduct v (G *ᵥ (A *ᵥ v))

theorem continuous_measured (G:M d)(v:Fin d→ℝ):
    Continuous (fun A:M d=>measured G A v):=by
  unfold measured dotProduct Matrix.mulVec
  fun_prop

theorem actual_measured_scaling (G H:M d)(v:Fin d→ℝ)(R:ℝ→M d)(C τ:ℝ)
    (h:∀ᶠ g in 𝓝[>] (0:ℝ),‖R g‖≤C):
    Tendsto (fun g=>measured G (evolutionMatrix H R τ g) v) (𝓝[>] (0:ℝ))
      (𝓝 (measured G (exp (-τ • H)) v)) :=
  (continuous_measured G v).continuousAt.tendsto.comp (controlled_long_log H R C τ h)

#print axioms controlled_long_log
#print axioms actual_measured_scaling
end AdS5CFT4.SUSY.FiniteRadial
