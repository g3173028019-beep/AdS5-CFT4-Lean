import AdS5CFT4.Protected.BoundaryPhotonMode

/-! Genuine on-shell radial Maxwell quadratic action per
transverse plane-wave Fourier mode. Integrability at the IR
end is derived from the original positive kinetic density via
actual Maxwell equation and bulk regularity, not discarding
an unknown boundary flux. L/g₅² prefactor will follow from the
physical metric/coordinate curl in the next module. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology

def energy(q z:ℝ):ℝ:=((slope q z)^2+q^2*(profile q z)^2)/z
def boundaryFlux(q z:ℝ):ℝ:=profile q z*slope q z/z
lemma actual_flux_jet{q z:ℝ}(hq:0<q)(hz:0<z):HasDerivAt (boundaryFlux q) (energy q z) z:=by
  have H:=(actual_profile_jet hq hz).mul (actual_slope_jet hq hz)
  convert H.fun_div (hasDerivAt_id z) hz.ne' using 1
  · rfl
  · unfold energy
    have J:=actual_Maxwell_radial hq hz
    have E:acceleration q z=slope q z/z+q^2*profile q z:=by linarith
    rw [E]
    simp only [id_eq,Pi.mul_apply]
    field_simp [hz.ne'] <;> ring
lemma flux_shape{q z:ℝ}(hz:0<z):boundaryFlux q z= -(q^2/2)*profile q z*moment 1 (arg q z):=by
  unfold boundaryFlux slope;field_simp [hz.ne'] <;> ring
lemma actual_flux_IR{q:ℝ}(hq:0<q):Tendsto (boundaryFlux q) atTop (𝓝 0):=by
  have H:=((actual_regular_interior hq).const_mul (-(q^2/2))).mul ((actual_moment_IR 1).comp (arg_IR hq))
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact (flux_shape (q:=q) hz).symm

theorem actual_on_shell_radial{q ε:ℝ}(hq:0<q)(hε:0<ε):
    (∫z in Ioi ε,energy q z)= -boundaryFlux q ε:=by
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg (a:=ε)
    (actual_flux_jet hq hε).continuousAt.continuousWithinAt
    (fun z hz=>actual_flux_jet hq (lt_trans hε hz))
    (fun z hz=>by have Z:0<z:=lt_trans hε hz;unfold energy;positivity)
    (actual_flux_IR hq)
  simpa using H
#print axioms actual_flux_jet
#print axioms actual_on_shell_radial
end AdS5CFT4.Protected.BoundaryPhoton
