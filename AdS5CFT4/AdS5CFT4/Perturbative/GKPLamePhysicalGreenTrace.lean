import AdS5CFT4.Perturbative.GKPLameGreenDetTrace
import AdS5CFT4.Perturbative.GKPLameEuclideanPhysical

/-! Restore the actual folded-string coordinate σ rather than leave
the determinant derivative in dimensionless x. h=Ω²≥0, ell=h/ω²;
the physical Green carries ω⁻¹ and its true integrated diagonal ω⁻².
The derivative of the actual physical monodromy readout is this
measured physical trace (within the selected bosonic sector). -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory Matrix
open scoped Topology Interval

def physicalGreen(p:Modulus)(h σ τ:ℝ):ℝ:=
    periodicGreen p (-(h/omega p^2)) (omega p*σ) (omega p*τ)/omega p
def physicalLogRead(p:Modulus)(h:ℝ):ℝ:=Real.log (Matrix.trace (physicalTransfer p (sqrt h))-2)

theorem physicalGreen_trace(p:Modulus)(h:ℝ):
    ∫σ in (0:ℝ)..2*π,physicalGreen p h σ σ=
      (∫x in (0:ℝ)..euFullPeriod p,periodicGreen p (-(h/omega p^2)) x x)/(omega p)^2:=by
  have T:omega p*(2*π)=euFullPeriod p:=by unfold omega euFullPeriod;field_simp [pi_pos.ne'] <;>ring
  unfold physicalGreen
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left (f:=fun x=>periodicGreen p (-(h/omega p^2)) x x) (omega_pos p).ne',
    mul_zero,T,smul_eq_mul]
  field_simp [(omega_pos p).ne'] <;>ring

theorem actual_physical_logRead(p:Modulus){h:ℝ}(H:0≤h):
    physicalLogRead p h=logTransferRead p (h/omega p^2):=by
  have E:euSpectral p (sqrt h)= -(h/omega p^2):=by unfold euSpectral;rw [div_pow,sq_sqrt H]
  unfold physicalLogRead logTransferRead
  rw [actual_physical_trace,E,euTransfer_trace p (neg_nonpos.mpr (div_nonneg H (sq_nonneg _)))]

theorem actual_physical_green_trace_jet(p:Modulus){h:ℝ}(H:0≤h):
    HasDerivWithinAt (physicalLogRead p)
      (∫σ in (0:ℝ)..2*π,physicalGreen p h σ σ) (Ioi h) h:=by
  let f:=fun t:ℝ=>t/omega p^2
  have P:0<omega p^2:=sq_pos_of_pos (omega_pos p)
  have A:0≤f h:=div_nonneg H P.le
  have D:HasDerivAt f (1/omega p^2) h:=(hasDerivAt_id h).div_const _
  have M:MapsTo f (Ioi h) (Ioi (f h)):=by
    intro k K
    exact (div_lt_div_iff_of_pos_right P).mpr K
  have J:HasDerivWithinAt (logTransferRead p ∘ f)
      ((∫x in (0:ℝ)..euFullPeriod p,periodicGreen p (-(f h)) x x)*(1/omega p^2)) (Ioi h) h:=
    (actual_logDet_trace_right p A).comp h D.hasDerivWithinAt M
  rw [physicalGreen_trace,div_eq_mul_one_div]
  apply J.congr
  · intro t T
    exact actual_physical_logRead p (le_of_lt (H.trans_lt T))
  · exact actual_physical_logRead p H

#print axioms physicalGreen_trace
#print axioms actual_physical_green_trace_jet
end AdS5CFT4.Perturbative.GKP.Lame
