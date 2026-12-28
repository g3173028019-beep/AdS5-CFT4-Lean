import AdS5CFT4.Gauge.TopologicalDiffusion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The precise stationary long-time variance normalization.
After the spatial zero-momentum integration and any necessary
contact-term/smearing prescription, suppose the real symmetrized
connected time correlation is continuous, even and L¹. For the actual
double observation-time integral, the long-time variance per time
equals the two-sided integrated autocorrelation. We do not assert
these regularity hypotheses for unsmeared interacting QFT distributions,
nor derive the quantum Chern--Simons stochastic process. -/
noncomputable section
namespace AdS5CFT4.Gauge.Topological
open Real Set Filter MeasureTheory
open scoped Topology Interval

def cumulative(C:ℝ→ℝ)(t:ℝ):ℝ:=∫u in (0:ℝ)..t,C u
def variance(C:ℝ→ℝ)(t:ℝ):ℝ:=∫v in (0:ℝ)..t,∫u in (0:ℝ)..t,C (v-u)

theorem cumulative_continuous {C:ℝ→ℝ}(hc:Continuous C):Continuous (cumulative C):=
  intervalIntegral.continuous_primitive (fun a b=>hc.intervalIntegrable a b) 0

theorem variance_actual {C:ℝ→ℝ}(hc:Continuous C)(ev:Function.Even C)(t:ℝ):
    variance C t=2*(∫v in (0:ℝ)..t,cumulative C v):=by
  have inner (v:ℝ):(∫u in (0:ℝ)..t,C (v-u))=cumulative C v+cumulative C (t-v):=by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have A: (∫u in v-t..0,C u)+(∫u in 0..v,C u)=∫u in v-t..v,C u:=
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have B:(∫u in v-t..0,C u)=cumulative C (t-v):=by
      have E:=intervalIntegral.integral_comp_neg (a:=0) (b:=t-v) C
      simpa only [show ∀ x, C (-x)=C x from ev,cumulative,neg_sub,neg_zero] using E.symm
    rw [←A,B]
    unfold cumulative;ring
  unfold variance
  simp_rw [inner]
  have D:=cumulative_continuous hc
  have E:IntervalIntegrable (fun v:ℝ=>cumulative C (t-v)) volume 0 t:=
    (D.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  calc
    (∫v in (0:ℝ)..t,cumulative C v+cumulative C (t-v))=
        (∫v in (0:ℝ)..t,cumulative C v)+(∫v in (0:ℝ)..t,cumulative C (t-v)):=
      intervalIntegral.integral_add (D.intervalIntegrable _ _) E
    _=_:=by rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero];ring

theorem cumulative_bound {C:ℝ→ℝ}(hi:Integrable C)(t:ℝ):
    ‖cumulative C t‖≤∫x,‖C x‖:=by
  unfold cumulative
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hi.norm (Eventually.of_forall fun _=>norm_nonneg _))

theorem cumulative_limit {C:ℝ→ℝ}(hi:Integrable C):
    Tendsto (cumulative C) atTop (𝓝 (∫u in Ioi (0:ℝ),C u)):=
  intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id

theorem normalized_variance {C:ℝ→ℝ}(hc:Continuous C)(ev:Function.Even C){t:ℝ}(tp:0<t):
    variance C t/t=2*(∫x in (0:ℝ)..1,cumulative C (t*x)):=by
  rw [variance_actual hc ev,intervalIntegral.integral_comp_mul_left _ tp.ne']
  simp only [mul_zero,mul_one,smul_eq_mul]
  ring

theorem actual_variance_rate {C:ℝ→ℝ}(hc:Continuous C)(hi:Integrable C)(ev:Function.Even C):
    Tendsto (fun t=>variance C t/t) atTop (𝓝 (2*(∫u in Ioi (0:ℝ),C u))) :=by
  let I:=∫u in Ioi (0:ℝ),C u
  let K:=∫x,‖C x‖
  have D:=cumulative_continuous hc
  have P:Tendsto (fun t:ℝ=>∫x in (0:ℝ)..1,cumulative C (t*x)) atTop (𝓝 I):=by
    have H:=intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ:=volume) (a:=0) (b:=1) (F:=fun t x=>cumulative C (t*x)) (f:=fun _=>I)
      (fun _=>K)
      (Eventually.of_forall fun t=>(D.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t=>Eventually.of_forall fun x _=>cumulative_bound hi (t*x))
      (intervalIntegrable_const)
      (Eventually.of_forall fun x hx=>by
        rw [uIoc_of_le zero_le_one] at hx
        exact (cumulative_limit hi).comp (tendsto_id.atTop_mul_const hx.1))
    simpa using H
  apply (P.const_mul (2:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (normalized_variance hc ev ht).symm

/-- With the physically supplied spatially integrated, symmetrized
regulated Q-correlation and its zero-frequency Kubo readout, the
long observation-time variance has exactly the bulk D3 coefficient. -/
theorem long_time_D3_variance {gs α L G10 G5 H r:ℝ}(gp:0<gs)(ha:0<α)(lp:0<L)
    (g10:0<G10)(g5:0<G5)(hp:0<H)(rp:0<r)(N:ℕ)
    (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
    {C:ℝ→ℝ}(hc:Continuous C)(hi:Integrable C)(ev:Function.Even C)
    (readout:2*(∫u in Ioi (0:ℝ),C u)=thetaDiffusion L H G10 gs):
    Tendsto (fun t=>variance C t/t) atTop
      (𝓝 ((tHooft gs N)^2*(AdS5CFT4.Moduli.Black.hawkingT L H)^4/(256*π^3))):=by
  rw [←D3_CS_diffusion gp ha lp g10 g5 hp rp N quantized iib red,←readout]
  exact actual_variance_rate hc hi ev
#print axioms variance_actual
#print axioms actual_variance_rate
#print axioms long_time_D3_variance
end AdS5CFT4.Gauge.Topological
