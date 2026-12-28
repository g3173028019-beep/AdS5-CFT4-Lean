import AdS5CFT4.Moduli.CoulombThresholdProbeSpectrum
import AdS5CFT4.Moduli.CoulombThresholdBrane
/-! Independent physical harmonic-function readout from the measured
inverse spectral moment. A selected probe color is not a geometric
source in the background: the remaining N unit-charge source D3s
are used in the original multicenter H. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Finset
open scoped BigOperators
lemma probe_actual_string_distance{N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(x:Positions (N+1))(j:Fin N):
 ‖centerD3 α g x 0-centerD3 α g x j.succ‖=stringScale α*probeMass g x j:=by
 have E:=root_actual_distance ap g x (probePairIndex j)
 change probeMass g x j=stringTension α*‖centerD3 α g x j.succ-centerD3 α g x 0‖ at E
 rw [norm_sub_rev,E]
 unfold stringTension
 rw [←mul_assoc,mul_inv_cancel₀ (stringScale_pos ap).ne',one_mul]
theorem actual_warp_from_inverse_spectrum{N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)
 (x:Positions (N+1))(sep:∀a:Fin N,rootD x (probePairIndex a)≠0)
 (B:RootPair (N+1)→FullScalarFrame)(hInf:ℝ):
 multiWarp hInf (fun j:Fin N=>centerD3 α g x j.succ) (fun _=>d3Charge gs α 1)
   (centerD3 α g x 0)-hInf=(48*gs/(π*α^2))*probeInverseMoment g x B:=by
 rw [(actual_probe_inverse_moment gp x sep B).2]
 unfold multiWarp
 rw [add_sub_cancel_left,mul_sum]
 apply sum_congr rfl;intro j _
 rw [probe_actual_string_distance ap]
 have m:probeMass g x j≠0:=(actual_probe_mass_pos gp x sep j).ne'
 unfold d3Charge stringScale
 simp only [Nat.cast_one,mul_one]
 field_simp [m,ap.ne',pi_ne_zero]
 <;>ring
#print axioms probe_actual_string_distance
#print axioms actual_warp_from_inverse_spectrum
end AdS5CFT4.Moduli.CoulombThreshold
