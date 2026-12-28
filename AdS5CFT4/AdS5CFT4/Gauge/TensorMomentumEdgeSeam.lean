import AdS5CFT4.Gauge.TensorMomentumEdgeMode
import AdS5CFT4.Gauge.TensorMomentumSeamAnalytic
import AdS5CFT4.Gauge.TensorMomentumRealHorizon
import AdS5CFT4.Gauge.ShearBoundarySeamContinuity
/-! Actual finite-k two-component horizon canonical seam extends
continuously to each positive real frequency. The weighted derivative
tail is bounded uniformly on the entire optical interval. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open scoped Topology
theorem closedGrowth_apply_cont {Y:ℂ→S} {z:ℂ} (hz:0≤z.re) (B:Band) (M:ContinuousWithinAt Y edgeSet z):
    ContinuousWithinAt (fun q=>closedGrowthOp B q (Y q)) edgeSet z:=by
  have Um:=tendsto_iff_norm_sub_tendsto_zero.mp M
  have D: Tendsto (fun q=>24*width B*‖Y q-Y z‖+
      ‖closedGrowthOp B q-closedGrowthOp B z‖*‖Y z‖) (𝓝[edgeSet] z) (𝓝 0):=by
    have S:=(Um.const_mul (24*width B)).add ((closedGrowth_norm_cont hz B).mul_const ‖Y z‖)
    simpa only [edgeSet,mul_zero,zero_mul,add_zero] using S
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' _ _ D
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have e:closedGrowthOp B q (Y q)-closedGrowthOp B z (Y z)=
      closedGrowthOp B q (Y q-Y z)+(closedGrowthOp B q-closedGrowthOp B z) (Y z):=by
      rw [map_sub]
      ext t;change closedGrowthOp B q (Y q) t-closedGrowthOp B z (Y z) t=
        (closedGrowthOp B q (Y q) t-closedGrowthOp B q (Y z) t)+(closedGrowthOp B q (Y z) t-closedGrowthOp B z (Y z) t)
      ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (closedGrowth_norm hq B) (norm_nonneg _))) (ContinuousLinearMap.le_opNorm _ _))
def kEdgeEnvSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=extn (kEdgeMode k B q) 0
def kEdgePrimeSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=
  -extn (closedGrowthOp B q (weightMap k B*kEdgeMode k B q)) 0
def kEdgeWaveSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*kEdgeEnvSeam k B q
def kEdgeMomentumSeam (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*(-q*kEdgeEnvSeam k B q+kEdgePrimeSeam k B q)
def kEdgeHorSeam (k:ℝ) (B:Band) (q:ℂ):UP:=
  ((scale B 0:ℂ)*kEdgeWaveSeam k B q,(invScale B 0:ℂ)*kEdgeMomentumSeam k B q+(mix B 0:ℂ)*kEdgeWaveSeam k B q)
theorem kEdgeHor_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (k:ℝ) (B:Band) (p:‖kEdgeScatter k B z‖≤1/2):
    ContinuousWithinAt (kEdgeHorSeam k B) edgeSet z:=by
  have M:=kEdgeMode_cont hz nz k B p
  have W:ContinuousWithinAt (fun q=>weightMap k B*kEdgeMode k B q) edgeSet z:=continuousWithinAt_const.mul M
  have E:ContinuousWithinAt (kEdgeEnvSeam k B) edgeSet z:=edge_ext_eval_cont M
  have P:ContinuousWithinAt (kEdgePrimeSeam k B) edgeSet z:=(edge_ext_eval_cont (closedGrowth_apply_cont hz B W)).neg
  have H:ContinuousWithinAt (fun q=>halfDC q B 0) edgeSet z:=by
    unfold halfDC
    exact (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousWithinAt
  have U:ContinuousWithinAt (kEdgeWaveSeam k B) edgeSet z:=H.mul E
  have V:ContinuousWithinAt (kEdgeMomentumSeam k B) edgeSet z:=H.mul ((continuousWithinAt_id.neg.mul E).add P)
  exact (continuousWithinAt_const.mul U).prodMk ((continuousWithinAt_const.mul V).add (continuousWithinAt_const.mul U))
theorem kEdgeHor_open {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):kEdgeHorSeam k B q=kSeamHor k B q:=by
  unfold kEdgeHorSeam kEdgeWaveSeam kEdgeMomentumSeam kEdgeEnvSeam kEdgePrimeSeam kSeamHor kSeamWave kSeamMomentum kSeamEnv kSeamPrime
  rw [kEdgeMode_open h,closedGrowth_open h]
theorem kEdgeHor_real (k:ℝ) {ω:ℝ} (h:0<ω):
    kEdgeHorSeam k (narrowRealK k ω h) (-I*(ω:ℂ))=rkHorPair k ω h 0:=by
  let B:=narrowRealK k ω h
  let q:ℂ:=-I*(ω:ℂ)
  have Q:0≤q.re:=by unfold q;simp [Complex.mul_re]
  have H:halfDC q B 0=RealFrequency.phase ω B 0:=by unfold halfDC RealFrequency.phase q;congr 1;push_cast;ring
  have E:kEdgeEnvSeam k B q=rkEnv k ω h 0:=by unfold kEdgeEnvSeam q rkEnv B;rw [kEdgeMode_real k h]
  have P:kEdgePrimeSeam k B q=rkPrime k ω h 0:=by
    unfold kEdgePrimeSeam closedGrowthOp;rw [dif_pos Q]
    rw [show (0:ℝ)=↑zseg from rfl,ext_val]
    change -growTailC q B (weightMap k B*kEdgeMode k B q) 0=rkPrime k ω h 0
    unfold q B;rw [kEdgeMode_real k h,edgeGrowth_real ω (narrowRealK k ω h) _ (by norm_num)]
    unfold rkPrime;ring
  unfold kEdgeHorSeam
  change ((scale B 0:ℂ)*kEdgeWaveSeam k B q,(invScale B 0:ℂ)*kEdgeMomentumSeam k B q+(mix B 0:ℂ)*kEdgeWaveSeam k B q)=_
  unfold kEdgeWaveSeam kEdgeMomentumSeam
  rw [H,E,P]
  unfold rkHorPair fromOptical rkWave rkMomentum q B
  ext1 <;>simp only [Prod.fst,Prod.snd] <;>ring
#print axioms kEdgeHor_cont
#print axioms kEdgeHor_real
end AdS5CFT4.Gauge.TensorMomentum
