import AdS5CFT4.Gauge.ShearEuclJostKernel
import Mathlib.Topology.MetricSpace.Contracting
/-! A regular damped Euclidean horizon branch at every positive momentum.
The Volterra operator is contracting on its actual optical band. This is
not an ODE initial datum at the singular endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology NNReal
def scatterE (Q:ℝ) (B:Band) (U:S) (t:ℝ):ℂ:=
  (tail (amp B U) t-growTail Q B U t)/(2*(Q:ℂ))
theorem scatterE_cont {Q:ℝ} (h:0<Q) (B:Band) (U:S):ContinuousOn (scatterE Q B U) (Icc (0:ℝ) 1):=
  ((tail_cont (amp_cont B U).measurable (amp_bound B U)).sub (growTail_cont h B U)).div_const _
def scatterMapE (Q:ℝ) (h:0<Q) (B:Band) (U:S):S where
  toFun t:=scatterE Q B U t
  continuous_toFun:=continuousOn_iff_continuous_restrict.mp (scatterE_cont h B U)
theorem dAmp_sub (Q:ℝ) (B:Band) (U V:S) (t:ℝ):
    dAmp Q B (U-V) t=dAmp Q B U t-dAmp Q B V t:=by
  unfold dAmp;rw [amp_sub];ring
theorem dAmp_tail_sub {Q:ℝ} (h:0<Q) (B:Band) (U V:S) (t:ℝ):
    tail (dAmp Q B (U-V)) t=tail (dAmp Q B U) t-tail (dAmp Q B V) t:=by
  unfold tail;simp_rw [dAmp_sub]
  exact intervalIntegral.integral_sub (bounded_interval (dAmp_measurable Q B U) (dAmp_bound h B U) ..)
    (bounded_interval (dAmp_measurable Q B V) (dAmp_bound h B V) ..)
theorem scatterE_sub {Q:ℝ} (h:0<Q) (B:Band) (U V:S) (t:ℝ):
    scatterE Q B (U-V) t=scatterE Q B U t-scatterE Q B V t:=by
  unfold scatterE growTail;rw [amp_tail_sub,dAmp_tail_sub h];ring
theorem scatterE_bound {Q:ℝ} (h:0<Q) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖scatterE Q B U t‖≤cap B U/Q:=by
  have A:=tail_bound ht.2 (amp_bound B U)
  have O:=growTail_bound h B U ht
  have e:‖2*(Q:ℂ)‖=2*Q:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h];norm_num
  unfold scatterE;rw [norm_div,e]
  apply (div_le_iff₀ (by positivity)).mpr
  have v:‖tail (amp B U) t-growTail Q B U t‖≤cap B U*(1-t)+cap B U*(1-t):=
    (norm_sub_le _ _).trans (add_le_add A O)
  apply v.trans
  have p:cap B U*(1-t)≤cap B U:=mul_le_of_le_one_right (cap_nonneg B U) (by linarith [ht.1])
  field_simp [h.ne'];linarith
theorem scatterE_norm {Q:ℝ} (h:0<Q) (B:Band) (U:S):
    ‖scatterMapE Q h B U‖≤cap B U/Q:=
  (ContinuousMap.norm_le _ (div_nonneg (cap_nonneg B U) h.le)).mpr (fun t=>scatterE_bound h B U t.property)
def affineE (Q:ℝ) (h:0<Q) (B:Band) (U:S):S:=ContinuousMap.const _ 1+scatterMapE Q h B U
theorem affineE_diff {Q:ℝ} (h:0<Q) (B:Band) (U V:S):affineE Q h B U-affineE Q h B V=scatterMapE Q h B (U-V):=by
  ext t;change 1+scatterE Q B U t-(1+scatterE Q B V t)=scatterE Q B (U-V) t
  rw [scatterE_sub h];ring
theorem contractingE {Q:ℝ} (h:0<Q):ContractingWith (1/2:ℝ≥0) (affineE Q h (narrow Q h)):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro U V;rw [dist_eq_norm,dist_eq_norm,affineE_diff]
  refine (scatterE_norm h (narrow Q h) (U-V)).trans ?_
  have k:24*width (narrow Q h)/Q≤(1/2:ℝ):=(div_le_iff₀ h).mpr (by linarith [narrow_bound h])
  unfold cap
  calc 24*width (narrow Q h)*‖U-V‖/Q=(24*width (narrow Q h)/Q)*‖U-V‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right k (norm_nonneg _)
def ingoingE (Q:ℝ) (h:0<Q):S:=(contractingE h).fixedPoint
theorem ingoingE_law {Q:ℝ} (h:0<Q) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (ingoingE Q h) t=1+scatterE Q (narrow Q h) (ingoingE Q h) t:=by
  let T:Seg:=⟨t,ht⟩
  have e:=congrArg (fun U:S=>U T) (contractingE h).fixedPoint_isFixedPt
  change 1+scatterE Q (narrow Q h) (ingoingE Q h) t=ingoingE Q h T at e
  rw [show extn (ingoingE Q h) t=ingoingE Q h T from ext_val _ T]
  exact e.symm
theorem ingoingE_horizon {Q:ℝ} (h:0<Q):extn (ingoingE Q h) 1=1:=by
  rw [ingoingE_law h (by norm_num)];simp [scatterE,growTail,tail_end]
theorem ingoingE_unique {Q:ℝ} (h:0<Q) (U:S)
    (E:∀t:Seg,U t=1+scatterE Q (narrow Q h) U t):U=ingoingE Q h:=by
  have e:affineE Q h (narrow Q h) U=U:=by ext t;exact (E t).symm
  exact (contractingE h).fixedPoint_unique e
#print axioms contractingE
#print axioms ingoingE_horizon
#print axioms ingoingE_unique
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

