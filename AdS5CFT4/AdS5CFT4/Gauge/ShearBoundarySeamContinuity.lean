import AdS5CFT4.Gauge.ShearBoundaryModeContinuity
import AdS5CFT4.Gauge.ShearComplexMatchAnalytic
import AdS5CFT4.Gauge.ShearRealScattering
/-! Both physical canonical horizon seam components extend
continuously to the actual real-frequency Jost seam. The derivative
envelope is itself the checked bounded tail operator applied to the
actual horizon mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open scoped Topology
def edgeSet:Set ℂ:={q|0≤q.re}
theorem edgeGrowth_mode_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (B:Band) (p:‖edgeScatter B z‖≤1/2):
    ContinuousWithinAt (fun q=>closedGrowthOp B q (edgeMode B q)) edgeSet z:=by
  have M:=edgeMode_cont hz nz B p
  have Um:=tendsto_iff_norm_sub_tendsto_zero.mp M
  have D: Tendsto (fun q=>24*width B*‖edgeMode B q-edgeMode B z‖+
      ‖closedGrowthOp B q-closedGrowthOp B z‖*‖edgeMode B z‖) (𝓝[edgeSet] z) (𝓝 0):=by
    have S:=(Um.const_mul (24*width B)).add ((closedGrowth_norm_cont hz B).mul_const ‖edgeMode B z‖)
    simpa only [edgeSet,mul_zero,zero_mul,add_zero] using S
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' _ _ D
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have e:closedGrowthOp B q (edgeMode B q)-closedGrowthOp B z (edgeMode B z)=
      closedGrowthOp B q (edgeMode B q-edgeMode B z)+(closedGrowthOp B q-closedGrowthOp B z) (edgeMode B z):=by
      rw [map_sub]
      ext t;change closedGrowthOp B q (edgeMode B q) t-closedGrowthOp B z (edgeMode B z) t=
        (closedGrowthOp B q (edgeMode B q) t-closedGrowthOp B q (edgeMode B z) t)+(closedGrowthOp B q (edgeMode B z) t-closedGrowthOp B z (edgeMode B z) t)
      ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (closedGrowth_norm hq B) (norm_nonneg _))) (ContinuousLinearMap.le_opNorm _ _))
def edgeEnvSeam (B:Band) (q:ℂ):ℂ:=extn (edgeMode B q) 0
def edgePrimeSeam (B:Band) (q:ℂ):ℂ:=-extn (closedGrowthOp B q (edgeMode B q)) 0
def edgeWaveSeam (B:Band) (q:ℂ):ℂ:=halfDC q B 0*edgeEnvSeam B q
def edgeMomentumSeam (B:Band) (q:ℂ):ℂ:=halfDC q B 0*(-q*edgeEnvSeam B q+edgePrimeSeam B q)
def edgeHorSeam (B:Band) (q:ℂ):UP:=
  ((scale B 0:ℂ)*edgeWaveSeam B q,(invScale B 0:ℂ)*edgeMomentumSeam B q+(mix B 0:ℂ)*edgeWaveSeam B q)
theorem edge_ext_eval_cont {Y:ℂ→S} {z:ℂ} (H:ContinuousWithinAt Y edgeSet z):
    ContinuousWithinAt (fun q=>extn (Y q) 0) edgeSet z:=by
  have E:(fun q=>extn (Y q) 0)=(fun q=>Y q zseg):=by funext q;exact ext_val _ zseg
  rw [E]
  exact (ContinuousMap.evalCLM ℂ zseg).continuous.continuousAt.comp_continuousWithinAt H
theorem edgeHorSeam_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (B:Band) (p:‖edgeScatter B z‖≤1/2):
    ContinuousWithinAt (edgeHorSeam B) edgeSet z:=by
  have E:ContinuousWithinAt (edgeEnvSeam B) edgeSet z:=edge_ext_eval_cont (edgeMode_cont hz nz B p)
  have P:ContinuousWithinAt (edgePrimeSeam B) edgeSet z:=(edge_ext_eval_cont (edgeGrowth_mode_cont hz nz B p)).neg
  have H:ContinuousWithinAt (fun q=>halfDC q B 0) edgeSet z:=by
    unfold halfDC
    exact (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousWithinAt
  have U:ContinuousWithinAt (edgeWaveSeam B) edgeSet z:=H.mul E
  have V:ContinuousWithinAt (edgeMomentumSeam B) edgeSet z:=H.mul ((continuousWithinAt_id.neg.mul E).add P)
  exact (continuousWithinAt_const.mul U).prodMk ((continuousWithinAt_const.mul V).add (continuousWithinAt_const.mul U))
theorem edgeHor_open {q:ℂ} (h:0<q.re) (B:Band):edgeHorSeam B q=seamHor B q:=by
  unfold edgeHorSeam edgeWaveSeam edgeMomentumSeam edgeEnvSeam edgePrimeSeam
    seamHor seamWave seamMomentum seamEnvelope seamPrime
  rw [edgeMode_open h,closedGrowth_open h]
theorem edgeHor_real {ω:ℝ} (h:0<ω):edgeHorSeam (narrow ω h) (-I*(ω:ℂ))=horPair ω h 0:=by
  let B:=narrow ω h
  let q:ℂ:=-I*(ω:ℂ)
  have Q:0≤q.re:=by unfold q;simp [Complex.mul_re]
  have H:halfDC q B 0=RealFrequency.phase ω B 0:=by unfold halfDC RealFrequency.phase q;congr 1;push_cast;ring
  have E:edgeEnvSeam B q=envl ω h 0:=by unfold edgeEnvSeam q envl B;rw [edgeMode_real h]
  have P:edgePrimeSeam B q=envPrime ω h 0:=by
    unfold edgePrimeSeam closedGrowthOp;rw [dif_pos Q]
    rw [show (0:ℝ)=↑zseg from rfl,ext_val]
    change -growTailC q B (edgeMode B q) 0=envPrime ω h 0
    unfold q B;rw [edgeMode_real h,edgeGrowth_real ω (narrow ω h) (ingoing ω h) (by norm_num)]
    unfold envPrime;ring
  unfold edgeHorSeam
  change ((scale B 0:ℂ)*edgeWaveSeam B q,(invScale B 0:ℂ)*edgeMomentumSeam B q+(mix B 0:ℂ)*edgeWaveSeam B q)=_
  unfold edgeWaveSeam edgeMomentumSeam
  rw [H,E,P]
  unfold horPair RealFrequency.tensor RealFrequency.canonical RealFrequency.wave RealFrequency.momentum q B
  ext1 <;>simp only [Prod.fst,Prod.snd] <;>ring
#print axioms edgeHorSeam_cont
#print axioms edgeHor_real
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

