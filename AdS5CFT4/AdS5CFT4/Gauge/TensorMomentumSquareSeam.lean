import AdS5CFT4.Gauge.TensorMomentumUVSquare
/-! Root-independent true UV canonical seam. The full source and
canonical slope, not just their leading coefficient, are polynomial
functions of q²+k². In particular the light-cone point is regular
in this UV parameterization. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def sourceSq (z:ℂ) (s:ℝ):ℂ:=1+alphaSq z*(s:ℂ)^2+betaSq z*((s:ℂ)^3*(rlog s:ℂ))
def sourceDSq (z:ℂ) (s:ℝ):ℂ:=2*alphaSq z*(s:ℂ)+betaSq z*((s:ℂ)^2*(4*(rlog s:ℂ)+(s:ℂ)))
def uTensorSq (z:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
  src*sourceSq z (us B u)+(us B u:ℂ)^4*extn V.1 u
def uSlopeSq (z:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
  src*sourceDSq z (us B u)+4*((us B u:ℂ)^3*extn V.1 u)+(us B u:ℂ)^4*extn V.2 u/(B.a:ℂ)
def uCanonSq (z:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):ℂ:=
  (black (us B u):ℂ)/(us B u:ℂ)^3*uSlopeSq z B src V u
def uvPairSq (z:ℂ) (B:Band) (src:ℂ) (V:X) (u:ℝ):UP:=(uTensorSq z B src V u,uCanonSq z B src V u)
theorem uvPairSq_eq {e z:ℂ} (E:e^2=z) (B:Band) (src:ℂ) (V:X) (u:ℝ):
    uvPairSq z B src V u=uvPairC e B src V u:=by
  unfold uvPairSq uvPairC uTensorSq uTensorC uCanonSq uCanonC uSlopeSq uSlopeC sourceSq sourceDSq sourceC sourceCD
  rw [alphaSq_eq E,betaSq_eq E]
theorem sourceSq_holo (s:ℝ) (z:ℂ):ContDiffAt ℂ ω (fun q=>sourceSq q s) z:=by
  unfold sourceSq
  exact (contDiffAt_const.add ((alphaSq_holo z).mul contDiffAt_const)).add ((betaSq_holo z).mul contDiffAt_const)
theorem sourceDSq_holo (s:ℝ) (z:ℂ):ContDiffAt ℂ ω (fun q=>sourceDSq q s) z:=by
  unfold sourceDSq
  exact ((contDiffAt_const.mul (alphaSq_holo z)).mul contDiffAt_const).add ((betaSq_holo z).mul contDiffAt_const)
theorem seamSq_holo {V:ℂ→X} {q:ℂ} (k:ℝ) (B:Band) (src:ℂ) (H:ContDiffAt ℂ ω V q):
    ContDiffAt ℂ ω (fun z=>uvPairSq (effSquare k z) B src (V z) 1) q:=by
  have A:ContDiffAt ℂ ω (fun z=>extn (V z).1 1) q:=ext_eval_holo (contDiffAt_fst.comp q H) oseg
  have D:ContDiffAt ℂ ω (fun z=>extn (V z).2 1) q:=ext_eval_holo (contDiffAt_snd.comp q H) oseg
  have E:ContDiffAt ℂ ω (effSquare k) q:=(contDiffAt_id.pow 2).add contDiffAt_const
  unfold uvPairSq uTensorSq uCanonSq uSlopeSq
  exact ((contDiffAt_const.mul ((sourceSq_holo _ _).comp q E)).add (contDiffAt_const.mul A)).prodMk
    (contDiffAt_const.mul (((contDiffAt_const.mul ((sourceDSq_holo _ _).comp q E)).add (contDiffAt_const.mul (contDiffAt_const.mul A))).add ((contDiffAt_const.mul D).div_const _)))
#print axioms uvPairSq_eq
#print axioms seamSq_holo
end AdS5CFT4.Gauge.TensorMomentum
