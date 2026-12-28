import AdS5CFT4.Gauge.MagneticWeakState
import AdS5CFT4.Gauge.MagneticWeakThermalMode
/-! # Exact finite-field double-integral identity
The regular horizon sets the integration constant to zero. Positivity and
the genuine asymptotic boundary frame identify the full height difference
with a convergent radial integral. This is valid before taking a weak-field
limit and does not assume exchange of that limit with either endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticGas MagneticHot MeasureTheory Set Filter Real
open scoped Topology Interval
def sampleC {H B:ℝ} (S:State H B) (v:ℝ):=C S (max 0 v)
theorem cC {H B:ℝ} (S:State H B):Continuous (sampleC S):=(Ccont S).comp_continuous (continuous_const.max continuous_id) (fun t=>le_max_left 0 t)
def avgC {H B:ℝ} (S:State H B) (t:ℝ):=(∫v in (0:ℝ)..t,sampleC S v)/t
def relA {H B:ℝ} (S:State H B) (t:ℝ):=A S t/(H^4*(exp t-1))
def density {H B:ℝ} (S:State H B) (t:ℝ):=bose1 t*avgC S t/relA S t
theorem primitive {H B t:ℝ} (S:State H B) (p:0<t):Q S t=B^2/32*(∫v in (0:ℝ)..t,sampleC S v):=by
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.le ((Qcont S).mono Icc_subset_Ici_self)
    (f':=fun v=>B^2/32*sampleC S v) (fun v hv=>by
      apply (QD S hv.1).congr_deriv;simp [sampleC,max_eq_right hv.1.le];ring)
    (((cC S).const_mul (B^2/32)).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,Qzero,sub_zero] at q;exact q.symm
theorem relPos {H B t:ℝ} (S:State H B) (h:0<H) (p:0<t):0<relA S t:=div_pos (Apos S h p) (mul_pos (pow_pos h _) (sub_pos.mpr (one_lt_exp_iff.mpr p)))
theorem avgNonneg {H B t:ℝ} (S:State H B) (h:0<H) (p:0<t):0≤avgC S t:=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall p.le (fun a=>(Cpos S h _ (le_max_left ..)).le)) p.le
theorem densityPos {H B t:ℝ} (S:State H B) (h:0<H) (p:0<t):0≤density S t:=
  div_nonneg (mul_nonneg (div_nonneg p.le (sub_nonneg.mpr (one_lt_exp_iff.mpr p).le)) (avgNonneg S h p)) (relPos S h p).le
theorem y_gradient {H B t:ℝ} (S:State H B) (h:0<H) (p:0<t):
    HasDerivAt (Y S) (B^2/(32*H^4)*density S t) t:=by
  apply (YD S h p).congr_deriv
  rw [primitive S p];unfold density bose1 avgC relA
  field_simp [h.ne',p.ne',(sub_pos.mpr (one_lt_exp_iff.mpr p)).ne',(Apos S h p).ne'] <;>ring
theorem exact_period {H B:ℝ} (S:State H B) (h:0<H):
    yUV S-yIR S=B^2/(32*H^4)*(∫t in Ioi 0,density S t):=by
  have E:=integral_Ioi_of_hasDerivAt_of_nonneg ((Ycont S) 0 (show (0:ℝ)≤0 from le_rfl))
    (fun t p=>y_gradient S h p) (fun t p=>mul_nonneg (div_nonneg (sq_nonneg B) (by positivity)) (densityPos S h p)) (Ytop S)
  rw [integral_const_mul,Yhor] at E;exact E.symm
theorem densityCont {H B:ℝ} (S:State H B) (h:0<H):ContinuousOn (density S) (Ioi 0):=by
  intro t p;have pt:0<t:=p;obtain ⟨pr,_⟩:=S.covered t pt;obtain ⟨N,Z,W⟩:=S.bg.jets _ pr
  have loc:ContinuousAt S.loc t:=S.locCont.continuousAt (Ici_mem_nhds pt)
  have A0:ContinuousAt (A S) t:=((((N.continuousAt.comp loc).pow 2).mul (Z.continuousAt.comp loc)).mul ((W.continuousAt.comp loc).pow 2)).div (radiusD H t).continuousAt (mul_pos h (exp_pos _)).ne'
  have R:ContinuousAt (relA S) t:=A0.div (continuousAt_const.mul (continuous_exp.continuousAt.sub continuousAt_const)) (mul_pos (pow_pos h _) (sub_pos.mpr (one_lt_exp_iff.mpr pt))).ne'
  have E:ContinuousAt bose1 t:=continuousAt_id.div (continuous_exp.continuousAt.sub continuousAt_const) (sub_pos.mpr (one_lt_exp_iff.mpr pt)).ne'
  have D:ContinuousAt (avgC S) t:=((intervalIntegral.integral_hasDerivAt_right ((cC S).intervalIntegrable 0 t) ((cC S).stronglyMeasurableAtFilter ..) (cC S).continuousAt).continuousAt).div continuousAt_id pt.ne'
  exact ((E.mul D).div R (relPos S h pt).ne').continuousWithinAt
#print axioms exact_period
end AdS5CFT4.Gauge.MagneticShear.WeakB
