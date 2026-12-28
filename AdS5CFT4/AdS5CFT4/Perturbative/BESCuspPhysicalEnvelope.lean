import AdS5CFT4.Perturbative.BESCuspAllCouplingReadout
import AdS5CFT4.Perturbative.BESCuspPositiveReadout

/-! Bind the actual regular BES scaling-function readout defined and
proved continuous previously to the new nonperturbative-in-g Hilbert
positivity envelope. The selected high-spin BES equation, not the
full interacting gauge theory or complete duality, remains the input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp

theorem physical_cusp_positive(g:ℝ)(G:g≠0):0<cusp g ∧ cusp g≤8*g^2:=
  physical_cusp_envelope g G (physicalQuotient g) (physicalQuotient_spec g)

theorem physical_cusp_zero:cusp 0=0:=by unfold cusp;norm_num

theorem physical_cusp_nonnegative(g:ℝ):0≤cusp g ∧ cusp g≤8*g^2:=by
  by_cases G:g=0
  · subst g
    rw [physical_cusp_zero]
    norm_num
  · obtain ⟨P,Q⟩:=physical_cusp_positive g G
    exact ⟨P.le,Q⟩

#print axioms physical_cusp_positive
#print axioms physical_cusp_nonnegative
end AdS5CFT4.Perturbative.BES.Cusp
