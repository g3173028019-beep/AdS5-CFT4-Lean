import AdS5CFT4.Gauge.STURCurrentDispersion
import AdS5CFT4.Moduli.D3Newton
/-! Absolute tree-level normalization from independently measured
D3 flux and five-dimensional Einstein–Hilbert reduction. Distinguish
the diagonal regular sum from the total including the homogeneous
momentum peak, whose weight over ω>0 is half the full δ mass.
The neutral free continuum sum is not used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUSumRule
open AdS5CFT4.Gauge.STUIncoherent
open scoped Topology BigOperators

theorem physical_endpoints {gs α G10 G r h:ℝ}(hg:0<gs)(ha:0<α)(h10:0<G10)
    (gp:0<G)(hr:0<r)(hp:0<h)(N:ℕ)
    (quantized:Moduli.magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:Moduli.EHZeroModeMatches 1 G10 G)
    (Q:Charge)(qp:∀i,0≤Q i)(i:Fin 3):
    static Q G i=(N:ℝ)^2*Q i/(8*π^2) ∧
    ultraviolet Q G i= -(N:ℝ)^2*(Q i-S1 Q/3)/(4*π^2):=by
  have N0:=Moduli.D3_five_newton_factor hg ha (by norm_num:0<(1:ℝ))
    h10 gp hr N quantized iib reduced
  have K:1/(16*π*G)=(N:ℝ)^2/(8*π^2):=by
    norm_num at N0
    calc _=(1/(2*π^2))*(π/(8*G)):=by field_simp [pi_ne_zero,gp.ne'] <;>ring
         _=_:=by rw [N0];ring
  have A:=(original_normalization gp hp qp i).1
  rw [A,show Q i/(16*π*G)=Q i*(1/(16*π*G)) by ring,K]
  constructor
  · ring
  · unfold ultraviolet a2
    rw [show -(2*(Q i-S1 Q/3))/(16*π*G)= -(2*(Q i-S1 Q/3))*(1/(16*π*G)) by ring,K]
    ring

theorem physical_regular_integral {Q:Charge}{G:ℝ}(i:Fin 3)
    (excess:ℝ→ℝ)(H:IntegrableOn excess (Ioi (0:ℝ)))
    (sum:Tendsto (regularAbel excess) atTop (𝓝 (π/2*(ultraviolet Q G i-static Q G i)))):
    (∫ω in Ioi (0:ℝ),excess ω)=π/2*(ultraviolet Q G i-static Q G i):=
  tendsto_nhds_unique (undamped H) sum

theorem actual_rank_sum {Q:Charge}{G:ℝ}{N:ℕ}(i:Fin 3)
    (D:static Q G i=(N:ℝ)^2*Q i/(8*π^2))
    (U:ultraviolet Q G i= -(N:ℝ)^2*(Q i-S1 Q/3)/(4*π^2))
    (excess:ℝ→ℝ)
    (H:Tendsto (regularAbel excess) atTop (𝓝 (π/2*(ultraviolet Q G i-static Q G i)))):
    Tendsto (regularAbel excess) atTop (𝓝 (-(N:ℝ)^2*(3*Q i-2*S1 Q/3)/(16*π))) ∧
    Tendsto (totalAbel Q G i excess) atTop (𝓝 (-(N:ℝ)^2*(Q i-S1 Q/3)/(8*π))):=by
  have A:=conditional_total_sum i excess H
  rw [D,U] at H
  rw [U] at A
  constructor
  · convert H using 2 <;>field_simp [pi_ne_zero] <;>ring
  · convert A using 2 <;>field_simp [pi_ne_zero] <;>ring

/-- After restoring the coherent peak, the sum over the three diagonal
optical channels has no dimension-two correction, although each
individual channel can be shifted with either sign. -/
theorem total_trace_cancellation (Q:Charge)(G:ℝ):
    (∑i:Fin 3,π/2*ultraviolet Q G i)=0:=by
  unfold ultraviolet a2 S1
  norm_num [Fin.sum_univ_three]
  ring

#print axioms physical_endpoints
#print axioms physical_regular_integral
#print axioms actual_rank_sum
#print axioms total_trace_cancellation
end AdS5CFT4.Gauge.STURCurrent
