import AdS5CFT4.Gauge.TensorMomentumFixedHorizon
import AdS5CFT4.Gauge.TensorMomentumUVHolomorphy
/-! Actual finite-k horizon and UV seam values are analytic finite
vectors at a fixed radial band. Both weighted envelope and weighted
growing-tail operator enter the genuine canonical momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def kSeamEnv (k:ℝ) (B:Band) (q:ℂ):ℂ:=extn (fixedTensorMode k B q) 0
def kSeamPrime (k:ℝ) (B:Band) (q:ℂ):ℂ:=
  -extn (growOperator B q (weightMap k B*fixedTensorMode k B q)) 0
def kSeamWave (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*kSeamEnv k B q
def kSeamMomentum (k:ℝ) (B:Band) (q:ℂ):ℂ:=halfDC q B 0*(-q*kSeamEnv k B q+kSeamPrime k B q)
def kSeamHor (k:ℝ) (B:Band) (q:ℂ):UP:=
  ((scale B 0:ℂ)*kSeamWave k B q,(invScale B 0:ℂ)*kSeamMomentum k B q+(mix B 0:ℂ)*kSeamWave k B q)
theorem kSeam_prime_actual {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):
    kSeamPrime k B q= -growTailC q B (weightMap k B*fixedTensorMode k B q) 0:=by
  unfold kSeamPrime growOperator;rw [dif_pos h]
  rw [show (0:ℝ)=↑zseg from rfl,ext_val];rfl
theorem kSeam_horizon_actual {k:ℝ} {q:ℂ} (J:KFixedJost k q) (eq:J.U=fixedTensorMode k J.band q):
    kSeamHor k J.band q=kFixedHorPair J 0:=by
  unfold kSeamHor kFixedHorPair fromOptical kFixedWave kFixedMomentum kFixedEnv kFixedPrime kSeamWave kSeamMomentum kSeamEnv
  rw [kSeam_prime_actual J.pos,eq]
theorem kSeam_horizon_holo {q:ℂ} (k:ℝ) (B:Band) (h:0<q.re) (m:ContDiffAt ℂ ω (fixedTensorMode k B) q):
    ContDiffAt ℂ ω (kSeamHor k B) q:=by
  have E:ContDiffAt ℂ ω (kSeamEnv k B) q:=ext_eval_holo m zseg
  have W:ContDiffAt ℂ ω (fun z=>weightMap k B*fixedTensorMode k B z) q:=contDiffAt_const.mul m
  have P0:ContDiffAt ℂ ω (fun z=>growOperator B z (weightMap k B*fixedTensorMode k B z)) q:=(grow_operator_holo B h).contDiffAt.clm_apply W
  have P:ContDiffAt ℂ ω (kSeamPrime k B) q:=(ext_eval_holo P0 zseg).neg
  have H:ContDiffAt ℂ ω (fun z=>halfDC z B 0) q:=by
    unfold halfDC;exact (contDiffAt_id.neg.mul contDiffAt_const).cexp
  have A:ContDiffAt ℂ ω (kSeamWave k B) q:=H.mul E
  have D:ContDiffAt ℂ ω (kSeamMomentum k B) q:=H.mul ((contDiffAt_id.neg.mul E).add P)
  exact (contDiffAt_const.mul A).prodMk ((contDiffAt_const.mul D).add (contDiffAt_const.mul A))
theorem kSeam_uv_holo {V:ℂ→X} {q:ℂ} (k:ℝ) (B:Band) (src:ℂ) (h:0<q.re) (H:ContDiffAt ℂ ω V q):
    ContDiffAt ℂ ω (fun z=>uvPairC (effRoot k z) B src (V z) 1) q:=by
  have A:ContDiffAt ℂ ω (fun z=>extn (V z).1 1) q:=ext_eval_holo (contDiffAt_fst.comp q H) oseg
  have D:ContDiffAt ℂ ω (fun z=>extn (V z).2 1) q:=ext_eval_holo (contDiffAt_snd.comp q H) oseg
  have E:=effRoot_holo k h
  unfold uvPairC uTensorC uCanonC uSlopeC
  exact ((contDiffAt_const.mul ((source_holo _ _).comp q E)).add (contDiffAt_const.mul A)).prodMk
    (contDiffAt_const.mul (((contDiffAt_const.mul ((sourceD_holo _ _).comp q E)).add (contDiffAt_const.mul (contDiffAt_const.mul A))).add ((contDiffAt_const.mul D).div_const _)))
#print axioms kSeam_horizon_holo
#print axioms kSeam_uv_holo
end AdS5CFT4.Gauge.TensorMomentum
