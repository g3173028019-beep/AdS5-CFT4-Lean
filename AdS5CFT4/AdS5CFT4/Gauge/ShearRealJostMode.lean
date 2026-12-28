import AdS5CFT4.Gauge.ShearRealJostTail
import Mathlib.Topology.MetricSpace.Contracting
/-! # Every positive real frequency has a genuine future-horizon Jost mode
The exact optical Volterra equation is solved on an adaptively narrow
physical horizon band, not by a low-frequency assumption.  The tail
operator norm is ≤24(1−a)/ω; a=1−min(1/4,ω/100) makes it contracting
for every ω>0. No outgoing homogeneous piece is admitted by this law. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology NNReal
def scatter (ω:ℝ) (B:Band) (U:S) (t:ℝ):ℂ:=
  (phase (-2*ω) B t*tail (osc (2*ω) B U) t-tail (amp B U) t)/(2*(ω:ℂ)*I)
theorem scatter_cont (ω:ℝ) (B:Band) (U:S):ContinuousOn (scatter ω B U) (Icc (0:ℝ) 1):=
  ((phase_tail_cont (osc_measurable (2*ω) B U) (osc_bound (2*ω) B U) (-2*ω) B).sub
    (tail_cont (amp_cont B U).measurable (amp_bound B U))).div_const _
def scatterMap (ω:ℝ) (B:Band) (U:S):S where
  toFun t:=scatter ω B U t
  continuous_toFun:=continuousOn_iff_continuous_restrict.mp (scatter_cont ω B U)
theorem scatter_sub (ω:ℝ) (B:Band) (U V:S) (t:ℝ):
  scatter ω B (U-V) t=scatter ω B U t-scatter ω B V t:=by
  unfold scatter;rw [amp_tail_sub,osc_tail_sub];ring
theorem scatter_bound {ω:ℝ} (h:0<ω) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖scatter ω B U t‖≤cap B U/ω:=by
  have A:=tail_bound ht.2 (amp_bound B U)
  have O:=tail_bound ht.2 (osc_bound (2*ω) B U)
  have e:‖2*(ω:ℂ)*I‖=2*ω:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,Complex.norm_I];norm_num
  unfold scatter;rw [norm_div,e]
  apply (div_le_iff₀ (by positivity)).mpr
  have v:‖phase (-2*ω) B t*tail (osc (2*ω) B U) t-tail (amp B U) t‖≤cap B U*(1-t)+cap B U*(1-t):=by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,phase_norm,one_mul];linarith
  apply v.trans
  have p:cap B U*(1-t)≤cap B U:=mul_le_of_le_one_right (cap_nonneg B U) (by linarith [ht.1])
  field_simp [h.ne'];linarith
theorem scatter_norm {ω:ℝ} (h:0<ω) (B:Band) (U:S):
    ‖scatterMap ω B U‖≤cap B U/ω:=
  (ContinuousMap.norm_le _ (div_nonneg (cap_nonneg B U) h.le)).mpr (fun t=>scatter_bound h B U t.property)
def affine (ω:ℝ) (B:Band) (U:S):S:=ContinuousMap.const _ 1+scatterMap ω B U
theorem affine_diff (ω:ℝ) (B:Band) (U V:S):affine ω B U-affine ω B V=scatterMap ω B (U-V):=by
  ext t;change 1+scatter ω B U t-(1+scatter ω B V t)=scatter ω B (U-V) t
  rw [scatter_sub];ring
theorem contracting {ω:ℝ} (h:0<ω):ContractingWith (1/2:ℝ≥0) (affine ω (narrow ω h)):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro U V;rw [dist_eq_norm,dist_eq_norm,affine_diff]
  refine (scatter_norm h (narrow ω h) (U-V)).trans ?_
  have k:24*width (narrow ω h)/ω≤(1/2:ℝ):=(div_le_iff₀ h).mpr (by linarith [narrow_bound h])
  unfold cap
  calc 24*width (narrow ω h)*‖U-V‖/ω=(24*width (narrow ω h)/ω)*‖U-V‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right k (norm_nonneg _)
def ingoing (ω:ℝ) (h:0<ω):S:=(contracting h).fixedPoint
theorem ingoing_law {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (ingoing ω h) t=1+scatter ω (narrow ω h) (ingoing ω h) t:=by
  let T:Seg:=⟨t,ht⟩
  have e:=congrArg (fun U:S=>U T) (contracting h).fixedPoint_isFixedPt
  change 1+scatter ω (narrow ω h) (ingoing ω h) t=ingoing ω h T at e
  rw [show extn (ingoing ω h) t=ingoing ω h T from ext_val _ T]
  exact e.symm
theorem ingoing_horizon {ω:ℝ} (h:0<ω):extn (ingoing ω h) 1=1:=by
  rw [ingoing_law h (by norm_num)];simp [scatter,tail_end]
theorem ingoing_unique {ω:ℝ} (h:0<ω) (U:S)
    (E:∀t:Seg,U t=1+scatter ω (narrow ω h) U t):U=ingoing ω h:=by
  have e:affine ω (narrow ω h) U=U:=by ext t;exact (E t).symm
  exact (contracting h).fixedPoint_unique e
#print axioms contracting
#print axioms ingoing_law
#print axioms ingoing_unique
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

