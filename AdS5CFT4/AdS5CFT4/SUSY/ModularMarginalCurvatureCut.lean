import AdS5CFT4.SUSY.ModularMarginalTransition
import AdS5CFT4.SUSY.MarginalSpectralRead

/-! Combine true finite spectral curvature with physical fixed
point source covariance. The raw primary transition matrix V
is chosen in a simultaneous orthonormal eigenbasis of the
dilatation and unitary duality; physical insertion covariance
is an input, separate from any differentiating choice of frame. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Real Complex Finset
open ModularSpectrum
variable {I:Type*}[Fintype I][DecidableEq I]

theorem S_actual_curvature_cut(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (V:Source I)(u:I→ℂ)(W:Covariant V u 0 Complex.I)(v:ℂ)
    (read:∀ i j,P.H1 0 i j= -cylinderTransition (V v i j)):
    P.e2.re=(P.H2 a a).re+8*π^4*
      ∑j∈(univ.erase a).filter (fun j=>u j+u a=0),
        Complex.normSq (V v j a)/(E a-E j):=by
  classical
  rw [physical_second_FH P F (V v) read]
  congr 1
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro j hj N
  have Q:u j+u a≠0:=by
    intro X
    exact N (mem_filter.mpr ⟨hj,X⟩)
  rw [S_transition_rule V u W v j a Q,Complex.normSq_zero,zero_div]

theorem S_actual_diagonal_zero(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (V:Source I)(u:I→ℂ)(W:Covariant V u 0 Complex.I)(v:ℂ)(N:u a≠0)
    (read:∀ i j,P.H1 0 i j= -cylinderTransition (V v i j)):
    P.e1 0=0:=by
  rw [physical_first_FH P F (V v) read,
    S_same_phase_zero V u W v a a rfl N,smul_zero]

#print axioms S_actual_curvature_cut
#print axioms S_actual_diagonal_zero
end AdS5CFT4.SUSY.MarginalSpectral
