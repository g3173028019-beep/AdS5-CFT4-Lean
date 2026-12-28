import AdS5CFT4.Gauge.STUSumRuleKinetic
import AdS5CFT4.Gauge.STUSumRuleBessel
import AdS5CFT4.Moduli.D3Newton
import AdS5CFT4.Moduli.STUBoundaryReadout
/-! Physical unequal-charge high-frequency shear first variation.
The same independent Bessel moments weigh the actual FG radial
and Euclidean clock kinetic corrections differently. This proves
the finite coefficient. The continuation to the complete ordered
retarded/dispersion sum uses explicitly supplied matching and
dispersion conditions, not a claim of a new all-frequency BVP. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Set Filter MeasureTheory AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.ShearSpectral
open scoped Topology
def born(Q:Charge)(M x:ℝ):ℝ:=
  radial4 Q M*(x*V x^2)+clock4 Q M*(x*U x^2)
def finiteUV(Q:Charge)(M:ℝ):ℝ:=∫x in Ioi (0:ℝ),born Q M x
theorem exact_finite_UV(Q:Charge)(M:ℝ):
    finiteUV Q M=6*M/5-spread Q/15:=by
  unfold finiteUV born
  rw [integral_add (split_V_integrable.const_mul _) (split_U_integrable.const_mul _),integral_const_mul,integral_const_mul,
    split_Bessel_moments.1,split_Bessel_moments.2]
  unfold radial4 clock4 a4 b4
  ring
theorem actual_finite_charge_correction {Q:Charge}{G h:ℝ}(gp:0<G):
    common 1 G*finiteUV Q (horizonM Q h)=
      2/5*(common 1 G*stateEnergy Q 1 h)-spread Q/(240*π*G):=by
  rw [exact_finite_UV]
  unfold common stateEnergy
  norm_num
  ring
theorem physical_tree_correction{Q:Charge}{gs α G10 G r h:ℝ}
    (gg:0<G)(ggs:0<gs)(ga:0<α)(g10:0<G10)(rp:0<r)(N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches 1 G10 G):
    common 1 G*finiteUV Q (horizonM Q h)=
      2/5*(common 1 G*stateEnergy Q 1 h)-(N:ℝ)^2*spread Q/(120*π^2):=by
  rw [actual_finite_charge_correction gg]
  have D:=AdS5CFT4.Moduli.D3_five_newton_factor ggs ga (by norm_num:0<(1:ℝ)) g10 gg rp N flux iib red
  norm_num at D
  have E:1/(16*π*G)=(N:ℝ)^2/(8*π^2):=by
    calc
      _=(π/(8*G))/(2*π^2):=by field_simp [gg.ne',pi_ne_zero];ring
      _=_:=by rw [D];ring
  congr 1
  calc
    _=(1/(16*π*G))*(spread Q/15):=by ring
    _=_:=by rw [E];ring
theorem charge_correction_nonnegative(Q:Charge):0≤spread Q:=by unfold spread;positivity
theorem charge_correction_eq_zero(Q:Charge):spread Q=0↔Q 0=Q 1∧Q 1=Q 2:=by
  unfold spread
  constructor
  · intro H
    constructor <;>nlinarith [sq_nonneg (Q 0-Q 1),sq_nonneg (Q 0-Q 2),sq_nonneg (Q 1-Q 2)]
  · rintro ⟨H,J⟩;rw [H,J];ring
#print axioms exact_finite_UV
#print axioms actual_finite_charge_correction
#print axioms physical_tree_correction
#print axioms charge_correction_eq_zero
end AdS5CFT4.Gauge.STUSumRule
