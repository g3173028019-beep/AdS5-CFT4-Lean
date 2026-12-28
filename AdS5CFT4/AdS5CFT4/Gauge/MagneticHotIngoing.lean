import AdS5CFT4.Gauge.MagneticHotStationary
import Mathlib.Topology.Piecewise
/-! # True ingoing regularity at a nonextremal magnetic horizon
Use the null EF coordinate v=t+∫dr/n. The naive 1/n pole cancels against
the solved stationary radial profile; the remainder admits a real C¹
extension through the proper horizon and fixes the constant DC momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot Real Filter Set MeasureTheory Function
open scoped Topology
def tortoise (m:Warp):ℝ→ℝ:=primitive (fun r=>(m.n r)⁻¹)
theorem inverse_cont {m:Warp} {B:ℝ} (h:OnShell m B):ContinuousOn (fun r=>(m.n r)⁻¹) (Ioi 0):=by
  intro r p;exact ((h.jets r p).1.continuousAt.inv₀ (h.positive r p).1.ne').continuousWithinAt
theorem ingoing_null {m:Warp} {B r:ℝ} (h:OnShell m B) (pr:0<r):
    -(1/(m.n r)^2)+(deriv (tortoise m) r)^2=0:=by
  rw [tortoise,(primitive_jet (inverse_cont h) pr).deriv];ring
def finiteSlope (c:Channel) (m:Warp) (E:ℝ):= -E*deriv (k c m) 0/(deriv m.n 0*k c m 0)
def regularRate (c:Channel) (m:Warp) (E:ℝ):ℝ→ℝ:=update (fun r=>rate c m E r-E*(m.n r)⁻¹) 0 (finiteSlope c m E)

private lemma secant {f:ℝ→ℝ} {d:ℝ} (h:HasDerivAt f d 0):
    Tendsto (fun t=>(f t-f 0)/t) (𝓝[≠] 0) (𝓝 d):=by
  apply h.tendsto_slope.congr';filter_upwards with z;rw [slope_def_field,sub_zero]
theorem removable {m:Warp} (H:Horizon m) (c:Channel) (E:ℝ):ContinuousAt (regularRate c m E) 0:=by
  unfold regularRate;apply continuousAt_update_same.mpr
  have k0:=kpos c H.positive.1 H.positive.2.1
  have q:(ContDiffAt ℝ 1 (k c m) 0):=kj c H.regular.2.1 H.regular.2.2
  have d:=secant (q.differentiableAt (by decide)).hasDerivAt
  have n:=secant (H.regular.1.differentiableAt (by decide)).hasDerivAt
  have m0:(∀ᶠr in 𝓝[≠] (0:ℝ),k c m r≠0):=(q.continuousAt.eventually_ne k0.ne').filter_mono nhdsWithin_le_nhds
  apply (((d.const_mul (-E)).div (n.mul (q.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) (mul_pos H.positive.2.2 k0).ne')).congr'
  filter_upwards [self_mem_nhdsWithin,m0] with r nr kr
  change (-E*((k c m r-k c m 0)/r))/(((m.n r-m.n 0)/r)*k c m r)=rate c m E r-E*(m.n r)⁻¹
  rw [H.zero,sub_zero];by_cases sn:m.n r=0
  · simp [rate,sn]
  · have a:r≠0:=nr;unfold rate;field_simp [a,kr,sn] <;>ring
theorem regular_half {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (c:Channel) (E:ℝ):
    ContinuousOn (regularRate c m E) (Ici 0):=by
  intro r hr;change 0≤r at hr;rcases hr.eq_or_lt with h|h
  · subst r;exact (removable H c E).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt;apply (continuousAt_update_of_ne h.ne').mpr
    exact ((rate_cont bg c E).continuousAt (Ioi_mem_nhds h)).sub (continuousAt_const.mul ((inverse_cont bg).continuousAt (Ioi_mem_nhds h)))

def efCorrection (c:Channel) (m:Warp) (E:ℝ) (r:ℝ):=
  primitive (fun s=>regularRate c m E (max 0 s)) r-limUnder atTop (primitive (rate c m E))
theorem ef_equal {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (E:ℝ):
    profile c m E r-E*tortoise m r=efCorrection c m E r:=by
  have H:primitive (rate c m E) r-E*tortoise m r=primitive (fun s=>regularRate c m E (max 0 s)) r:=by
    unfold tortoise primitive
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (ij (rate_cont bg c E) pr) ((ij (inverse_cont bg) pr).const_mul E)]
    apply intervalIntegral.integral_congr;intro s hs
    have v:=in_interval pr hs;change rate c m E s-E*(m.n s)⁻¹=regularRate c m E (max 0 s);rw [max_eq_right v.le,regularRate,update_of_ne v.ne']
  unfold profile efCorrection;linear_combination H

theorem ef_regular {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (c:Channel) (E:ℝ):
    HasDerivAt (efCorrection c m E) (finiteSlope c m E) 0:=by
  have C:Continuous (fun s=>regularRate c m E (max 0 s)):=(regular_half bg H c E).comp_continuous
    (continuous_const.max continuous_id) (fun t=>le_max_left 0 t)
  have D:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 1 0) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  unfold efCorrection primitive;apply (D.sub_const _).congr_deriv;simp [regularRate]

/-- Any other regular ingoing stationary solution must have the same DC momentum. -/
theorem uniquely_selected {m:Warp} (H:Horizon m) (c:Channel) (E J:ℝ) {U V:ℝ→ℝ}
    (constant:∀r:ℝ,0<r→flux m c U r=J)
    (EF:∀r:ℝ,0<r→deriv U r=E/(m.n r)+deriv V r)
    (nonzero:∀r:ℝ,0<r→0<m.n r) (Vreg:ContDiffAt ℝ 1 V 0):J=E*k c m 0:=by
  have Vc:ContinuousAt (deriv V) 0:=((Vreg.fderiv_right (m:=0) (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const).continuousAt
  have K:ContinuousAt (k c m) 0:=(kj c H.regular.2.1 H.regular.2.2).continuousAt
  have D:=((K.const_mul E).add ((H.regular.1.continuousAt.mul K).mul Vc)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  change Tendsto (fun r=>E*k c m r+m.n r*k c m r*deriv V r) (𝓝[>] 0) (𝓝 (E*k c m 0+m.n 0*k c m 0*deriv V 0)) at D
  simp only [H.zero,zero_mul,add_zero] at D
  apply tendsto_nhds_unique (f:=fun _:ℝ=>J) (l:=𝓝[>] 0) tendsto_const_nhds
  apply D.congr';filter_upwards [self_mem_nhdsWithin] with r pr
  rw [←constant r pr,flux,EF r pr];change E*k c m r+m.n r*k c m r*deriv V r=m.n r*k c m r*(E/m.n r+deriv V r)
  field_simp [(nonzero r pr).ne'] <;>ring
#print axioms ef_equal
#print axioms ef_regular
#print axioms uniquely_selected
end AdS5CFT4.Gauge.MagneticShear
