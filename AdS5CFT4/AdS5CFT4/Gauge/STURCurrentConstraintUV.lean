import AdS5CFT4.Gauge.STUIncoherentFlux
import AdS5CFT4.Gauge.RCurrentOPEReadout
import AdS5CFT4.Gauge.STUSumRuleMetric
/-! The homogeneous metric-momentum constraint introduces an actual
rank-one Maxwell mixing term at nonzero frequency. Its true inverse-r
density is O(z³), not an additional O(z) effect. A controlled positive
vacuum-profile integral bound applies to any mixture of the three
source amplitudes, independently of the finite-density BVP. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUIncoherent
open AdS5CFT4.Gauge.RCurrentOPE AdS5CFT4.Protected.BoundaryPhoton
open AdS5CFT4.Gauge.STUSumRule
open scoped BigOperators Topology

def wave (q z:ℝ)(a:Vec):Vec:=fun i=>a i*profile q z
def mixDensity (Q:Charge)(M q z:ℝ)(a:Vec):ℝ:=
  4*M*(overlap Q a)^2*z^3*(profile q z)^2/Harm Q (z^2)
def mixMajorant (Q:Charge)(M q z:ℝ)(a:Vec):ℝ:=
  4*M*(overlap Q a)^2*z^3*(profile q z)^2

theorem true_radial_constraint {Q:Charge}{M z:ℝ}(mp:0<M)(zp:0<z)
    (qp:∀i,0≤Q i)(q:ℝ)(a:Vec):
    z⁻¹^2*(∑i:Fin 3,wave q z a i*massAction Q M z⁻¹ (wave q z a) i)=
      mixDensity Q M q z a:=by
  simp_rw [physical_mass_action mp (inv_pos.mpr zp) qp]
  rw [actual_Harm_P zp]
  unfold mixDensity wave overlap
  norm_num [Fin.sum_univ_three]
  field_simp [zp.ne', (actual_Harm_pos zp qp).ne'] <;>ring

theorem harmonic_ge_one {Q:Charge}(qp:∀i,0≤Q i)(z:ℝ):
    1≤Harm Q (z^2):=by
  have H(i:Fin 3):1≤1+Q i*z^2:=le_add_of_nonneg_right (mul_nonneg (qp i) (sq_nonneg z))
  unfold Harm
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (H 0) (H 1)) (H 2)

theorem bound_point {Q:Charge}{M q z:ℝ}(mp:0<M)(zp:0<z)
    (qp:∀i,0≤Q i)(a:Vec):
    0≤mixDensity Q M q z a ∧ mixDensity Q M q z a≤mixMajorant Q M q z a:=by
  unfold mixDensity mixMajorant
  have H:=harmonic_ge_one qp z
  have B:0≤4*M*(overlap Q a)^2*z^3*(profile q z)^2:=by positivity
  constructor
  · exact div_nonneg B (actual_Harm_pos zp qp).le
  · exact div_le_self B H

theorem strong_profile_bound {Q:Charge}{M q:ℝ}(mp:0<M)(hq:0<q)
    (qp:∀i,0≤Q i)(a:Vec):
    IntegrableOn (fun z=>mixDensity Q M q z a) (Ioi (0:ℝ)) ∧
      0≤(∫z in Ioi (0:ℝ),mixDensity Q M q z a) ∧
      (∫z in Ioi (0:ℝ),mixDensity Q M q z a)≤
        32*M*(overlap Q a)^2/(5*q^4):=by
  have A:=temporal_moment hq
  have E:(fun z=>mixMajorant Q M q z a)=fun z=> (4*M*(overlap Q a)^2/q^2)*temporalWork q z:=by
    funext z;unfold mixMajorant temporalWork;field_simp [hq.ne'] <;>ring
  have J:IntegrableOn (fun z=>mixMajorant Q M q z a) (Ioi (0:ℝ)):=by
    rw [E];exact A.1.const_mul _
  have C:ContinuousOn (fun z=>mixDensity Q M q z a) (Ioi (0:ℝ)):=by
    have Pr:ContinuousOn (profile q) (Ioi (0:ℝ)):=fun z hz=>
      (actual_profile_jet hq hz).continuousAt.continuousWithinAt
    have H:ContinuousOn (fun z=>Harm Q (z^2)) (Ioi (0:ℝ)):=by
      apply Continuous.continuousOn;unfold Harm;fun_prop
    unfold mixDensity
    exact (((continuousOn_const.mul (continuous_id.pow 3).continuousOn).mul (Pr.pow 2)).div H
      (fun z hz=>(actual_Harm_pos hz qp).ne'))
  have D:IntegrableOn (fun z=>mixDensity Q M q z a) (Ioi (0:ℝ)):=by
    apply J.mono' (C.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (bound_point mp hz qp a).1]
    exact (bound_point mp hz qp a).2
  refine ⟨D,?_,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (bound_point mp hz qp a).1
  · calc
      _≤∫z in Ioi (0:ℝ),mixMajorant Q M q z a:=by
        apply integral_mono_ae D J
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact (bound_point mp hz qp a).2
      _=_:=by
        rw [E,integral_const_mul,A.2]
        field_simp [hq.ne'] <;>ring

#print axioms true_radial_constraint
#print axioms strong_profile_bound
end AdS5CFT4.Gauge.STURCurrent
