import AdS5CFT4.Gauge.ShearComplexHorizonHolomorphic
import AdS5CFT4.Gauge.ShearComplexUVHolomorphic
import AdS5CFT4.Gauge.ShearComplexFixedMatch
/-! The actual fixed-band horizon and regular UV seam values vary
holomorphically as finite vectors. No adaptive radial coordinates are
differentiated and no determinant is assumed nonzero. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def zseg:Seg:=⟨0,by norm_num⟩
def oseg:Seg:=⟨1,by norm_num⟩
theorem ext_eval_holo {Y:ℂ→S} {q:ℂ} (A:ContDiffAt ℂ ω Y q) (t:Seg):
    ContDiffAt ℂ ω (fun z=>extn (Y z) (t:ℝ)) q:=by
  simp_rw [ext_val]
  exact (ContinuousMap.evalCLM ℂ t).contDiff.contDiffAt.comp q A
def seamEnvelope (B:Band) (q:ℂ):ℂ:=extn (localMode B q) 0
def seamPrime (B:Band) (q:ℂ):ℂ:=-extn (growOperator B q (localMode B q)) 0
def seamWave (B:Band) (q:ℂ):ℂ:=halfDC q B 0*seamEnvelope B q
def seamMomentum (B:Band) (q:ℂ):ℂ:=halfDC q B 0*(-q*seamEnvelope B q+seamPrime B q)
def seamHor (B:Band) (q:ℂ):UP:=
  ((scale B 0:ℂ)*seamWave B q,(invScale B 0:ℂ)*seamMomentum B q+(mix B 0:ℂ)*seamWave B q)
theorem seam_prime_actual {q:ℂ} (h:0<q.re) (B:Band):
    seamPrime B q= -growTailC q B (localMode B q) 0:=by
  unfold seamPrime growOperator;rw [dif_pos h]
  rw [show (0:ℝ)=↑zseg from rfl,ext_val];rfl
theorem seam_horizon_actual {q:ℂ} (J:FixedJost q) (eq:J.U=localMode J.band q):
    seamHor J.band q=fixedHorPair J 0:=by
  unfold seamHor fixedHorPair fixedTensor fixedCanonical fixedWave fixedMomentum fixedEnvelope fixedPrime seamWave seamMomentum seamEnvelope
  rw [seam_prime_actual J.pos,eq]
theorem seam_horizon_holo {q:ℂ} (B:Band) (h:0<q.re) (m:ContDiffAt ℂ ω (localMode B) q):
    ContDiffAt ℂ ω (seamHor B) q:=by
  have E:ContDiffAt ℂ ω (seamEnvelope B) q:=ext_eval_holo m zseg
  have P0:ContDiffAt ℂ ω (fun z=>growOperator B z (localMode B z)) q:=(grow_operator_holo B h).contDiffAt.clm_apply m
  have P:ContDiffAt ℂ ω (seamPrime B) q:=(ext_eval_holo P0 zseg).neg
  have H:ContDiffAt ℂ ω (fun z=>halfDC z B 0) q:=by
    unfold halfDC
    exact (contDiffAt_id.neg.mul contDiffAt_const).cexp
  have A:ContDiffAt ℂ ω (seamWave B) q:=H.mul E
  have D:ContDiffAt ℂ ω (seamMomentum B) q:=H.mul ((contDiffAt_id.neg.mul E).add P)
  exact (contDiffAt_const.mul A).prodMk ((contDiffAt_const.mul D).add (contDiffAt_const.mul A))
theorem alpha_holo (q:ℂ):ContDiffAt ℂ ω alphaC q:=by
  unfold alphaC;exact ((contDiffAt_id.pow 2).neg).div_const 4
theorem beta_holo (q:ℂ):ContDiffAt ℂ ω betaC q:=by
  unfold betaC;exact ((contDiffAt_id.pow 4).neg).div_const 16
theorem source_holo (s:ℝ) (q:ℂ):ContDiffAt ℂ ω (fun z=>sourceC z s) q:=by
  unfold sourceC
  exact (contDiffAt_const.add ((alpha_holo q).mul contDiffAt_const)).add ((beta_holo q).mul contDiffAt_const)
theorem sourceD_holo (s:ℝ) (q:ℂ):ContDiffAt ℂ ω (fun z=>sourceCD z s) q:=by
  unfold sourceCD
  exact ((contDiffAt_const.mul (alpha_holo q)).mul contDiffAt_const).add ((beta_holo q).mul contDiffAt_const)
theorem seam_uv_holo {V:ℂ→X} {q:ℂ} (B:Band) (src:ℂ) (H:ContDiffAt ℂ ω V q):
    ContDiffAt ℂ ω (fun z=>uvPairC z B src (V z) 1) q:=by
  have A:ContDiffAt ℂ ω (fun z=>extn (V z).1 1) q:=ext_eval_holo (contDiffAt_fst.comp q H) oseg
  have D:ContDiffAt ℂ ω (fun z=>extn (V z).2 1) q:=ext_eval_holo (contDiffAt_snd.comp q H) oseg
  unfold uvPairC uTensorC uCanonC uSlopeC
  exact ((contDiffAt_const.mul (source_holo _ q)).add (contDiffAt_const.mul A)).prodMk
    (contDiffAt_const.mul (((contDiffAt_const.mul (sourceD_holo _ q)).add (contDiffAt_const.mul (contDiffAt_const.mul A))).add ((contDiffAt_const.mul D).div_const _)))
theorem determinant_holo {U V:ℂ→UP} {q:ℂ} (A:ContDiffAt ℂ ω U q) (D:ContDiffAt ℂ ω V q):
    ContDiffAt ℂ ω (fun z=>uvDet (U z) (V z)) q:=by
  unfold uvDet
  exact ((contDiffAt_fst.comp q A).mul (contDiffAt_snd.comp q D)).sub ((contDiffAt_snd.comp q A).mul (contDiffAt_fst.comp q D))
#print axioms seam_horizon_holo
#print axioms seam_uv_holo
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

