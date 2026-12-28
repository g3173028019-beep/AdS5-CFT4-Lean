import AdS5CFT4.Gauge.ShearComplexJostKernel
import Mathlib.Topology.MetricSpace.Contracting
/-! Actual horizon Jost state for arbitrary complex damped frequency.
The adaptive band shrinks according to Re q, and the denominator uses
the actual complex q. Uniform contraction follows from |q|≥Re q. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology NNReal
theorem q_ne {q:ℂ} (h:0<q.re):q≠0:=by intro z;rw [z,Complex.zero_re] at h;exact (lt_irrefl _ h)
theorem re_norm {q:ℂ} (h:0<q.re):q.re≤‖q‖:=by simpa only [abs_of_pos h] using Complex.abs_re_le_norm q
def cBand (q:ℂ) (h:0<q.re):Band:=narrow q.re h
def scatterC (q:ℂ) (B:Band) (U:S) (t:ℝ):ℂ:=(tail (amp B U) t-growTailC q B U t)/(2*q)
theorem scatterC_cont {q:ℂ} (h:0<q.re) (B:Band) (U:S):ContinuousOn (scatterC q B U) (Icc (0:ℝ) 1):=
  ((tail_cont (amp_cont B U).measurable (amp_bound B U)).sub (growTailC_cont h B U)).div_const _
def scatterMapC (q:ℂ) (h:0<q.re) (B:Band) (U:S):S where
  toFun t:=scatterC q B U t
  continuous_toFun:=continuousOn_iff_continuous_restrict.mp (scatterC_cont h B U)
theorem dAmpC_sub (q:ℂ) (B:Band) (U V:S) (t:ℝ):dAmpC q B (U-V) t=dAmpC q B U t-dAmpC q B V t:=by unfold dAmpC;rw [amp_sub];ring
theorem dAmpC_tail_sub {q:ℂ} (h:0<q.re) (B:Band) (U V:S) (t:ℝ):
    tail (dAmpC q B (U-V)) t=tail (dAmpC q B U) t-tail (dAmpC q B V) t:=by
  unfold tail;simp_rw [dAmpC_sub]
  exact intervalIntegral.integral_sub (bounded_interval (dAmpC_measurable q B U) (dAmpC_bound h B U) ..)
    (bounded_interval (dAmpC_measurable q B V) (dAmpC_bound h B V) ..)
theorem scatterC_sub {q:ℂ} (h:0<q.re) (B:Band) (U V:S) (t:ℝ):
    scatterC q B (U-V) t=scatterC q B U t-scatterC q B V t:=by
  unfold scatterC growTailC;rw [amp_tail_sub,dAmpC_tail_sub h];ring
theorem scatterC_bound {q:ℂ} (h:0<q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖scatterC q B U t‖≤cap B U/‖q‖:=by
  have A:=tail_bound ht.2 (amp_bound B U)
  have O:=growTailC_bound h B U ht
  have e:‖2*q‖=2*‖q‖:=by rw [norm_mul];norm_num
  have qp:0<‖q‖:=norm_pos_iff.mpr (q_ne h)
  unfold scatterC;rw [norm_div,e]
  apply (div_le_iff₀ (by positivity)).mpr
  have v:‖tail (amp B U) t-growTailC q B U t‖≤cap B U*(1-t)+cap B U*(1-t):=
    (norm_sub_le _ _).trans (add_le_add A O)
  apply v.trans
  have p:cap B U*(1-t)≤cap B U:=mul_le_of_le_one_right (cap_nonneg B U) (by linarith [ht.1])
  field_simp [qp.ne'];linarith
theorem scatterC_norm {q:ℂ} (h:0<q.re) (B:Band) (U:S):
    ‖scatterMapC q h B U‖≤cap B U/‖q‖:=
  (ContinuousMap.norm_le _ (div_nonneg (cap_nonneg B U) (norm_nonneg _))).mpr fun t=>scatterC_bound h B U t.property
def affineC (q:ℂ) (h:0<q.re) (B:Band) (U:S):S:=ContinuousMap.const _ 1+scatterMapC q h B U
theorem affineC_diff {q:ℂ} (h:0<q.re) (B:Band) (U V:S):affineC q h B U-affineC q h B V=scatterMapC q h B (U-V):=by
  ext t;change 1+scatterC q B U t-(1+scatterC q B V t)=scatterC q B (U-V) t
  rw [scatterC_sub h];ring
theorem contractingC {q:ℂ} (h:0<q.re):ContractingWith (1/2:ℝ≥0) (affineC q h (cBand q h)):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro U V;rw [dist_eq_norm,dist_eq_norm,affineC_diff]
  refine (scatterC_norm h (cBand q h) (U-V)).trans ?_
  have qp:0<‖q‖:=norm_pos_iff.mpr (q_ne h)
  have W:width (cBand q h)≤‖q‖/100:=(narrow_bound h).trans (div_le_div_of_nonneg_right (re_norm h) (by norm_num))
  have k:24*width (cBand q h)/‖q‖≤(1/2:ℝ):=(div_le_iff₀ qp).mpr (by linarith)
  unfold cap
  calc 24*width (cBand q h)*‖U-V‖/‖q‖=(24*width (cBand q h)/‖q‖)*‖U-V‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right k (norm_nonneg _)
def ingoingC (q:ℂ) (h:0<q.re):S:=(contractingC h).fixedPoint
theorem ingoingC_law {q:ℂ} (h:0<q.re) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (ingoingC q h) t=1+scatterC q (cBand q h) (ingoingC q h) t:=by
  let t0:Seg:=⟨t,ht⟩
  have e:=congrArg (fun U:S=>U t0) (contractingC h).fixedPoint_isFixedPt
  change 1+scatterC q (cBand q h) (ingoingC q h) t=ingoingC q h t0 at e
  rw [show extn (ingoingC q h) t=ingoingC q h t0 from ext_val _ t0]
  exact e.symm
theorem ingoingC_horizon {q:ℂ} (h:0<q.re):extn (ingoingC q h) 1=1:=by
  rw [ingoingC_law h (by norm_num)];simp [scatterC,growTailC,tail_end]
theorem ingoingC_unique {q:ℂ} (h:0<q.re) (U:S)
    (E:∀t:Seg,U t=1+scatterC q (cBand q h) U t):U=ingoingC q h:=by
  have e:affineC q h (cBand q h) U=U:=by ext t;exact (E t).symm
  exact (contractingC h).fixedPoint_unique e
#print axioms contractingC
#print axioms ingoingC_unique
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

