import AdS5CFT4.Gauge.TensorMomentumUVHolomorphy
/-! Root-free UV parameterization by the actual effective squared
momentum. This is essential at the light cone q²+k²=0: the true UV
Euler coefficients are polynomial, although a chosen scalar square
root need not be analytic there. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def alphaSq (z:ℂ):ℂ:= -z/4
def betaSq (z:ℂ):ℂ:= -z^2/16
theorem alphaSq_eq {e z:ℂ} (E:e^2=z):alphaSq z=alphaC e:=by unfold alphaSq alphaC;rw [E]
theorem betaSq_eq {e z:ℂ} (E:e^2=z):betaSq z=betaC e:=by unfold betaSq betaC;rw [show e^4=(e^2)^2 by ring,E]
def coefSq (z:ℂ) (k:ℝ) (B:Band):S:=C0map B+z•C2map B-kCoefCorr k B
def sourceMapSq (z:ℂ) (B:Band):S:=ContinuousMap.const _ 1+alphaSq z•kSource2 B+betaSq z•kSource4log B
def tipSq (z:ℂ) (k:ℝ) (B:Band):S:=
    (-(B.a:ℂ)^2)•(z•H2map B+z^2•H4map B+z^3•H6map B)-kTipCorr k B*sourceMapSq z B
def uvDataSq (z:ℂ) (k:ℝ) (B:Band) (src vev:ℂ):Data:=
  ⟨0,vev,0,1,coefSq z k B,realMap (uvCoefD B) (uvCoefD_cont B),0,0,src•tipSq z k B⟩
theorem uvDataSq_eq {e z:ℂ} (E:e^2=z) (k:ℝ) (B:Band) (src vev:ℂ):
    uvDataSq z k B src vev=uvDataK e k B src vev:=by
  have A:coefSq z k B=complexMap (uvCoefK e k B) (uvCoefK_cont e k B):=by unfold coefSq;rw [coefK_map,coef_map_poly,E]
  have S:sourceMapSq z B=kSourceMap e B:=by unfold sourceMapSq;rw [sourceK_map,alphaSq_eq E,betaSq_eq E]
  have D:tipSq z k B=complexMap (uvHK e k B) (uvHK_cont e k B):=by
    unfold tipSq;rw [tipK_map,tip_map_poly,S,show e^4=(e^2)^2 by ring,show e^6=(e^2)^3 by ring,E]
  unfold uvDataSq uvDataK;rw [A,D]
theorem alphaSq_holo (z:ℂ):ContDiffAt ℂ ω alphaSq z:=by unfold alphaSq;exact contDiffAt_id.neg.div_const 4
theorem betaSq_holo (z:ℂ):ContDiffAt ℂ ω betaSq z:=by unfold betaSq;exact (contDiffAt_id.pow 2).neg.div_const 16
theorem sourceMapSq_holo (B:Band) (z:ℂ):ContDiffAt ℂ ω (fun q=>sourceMapSq q B) z:=by
  unfold sourceMapSq
  exact (contDiffAt_const.add ((alphaSq_holo z).smul contDiffAt_const)).add ((betaSq_holo z).smul contDiffAt_const)
theorem coefSq_holo (B:Band) (k:ℝ) (z:ℂ):ContDiffAt ℂ ω (fun q=>coefSq q k B) z:=by
  unfold coefSq;exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).sub contDiffAt_const
theorem tipSq_holo (B:Band) (k:ℝ) (z:ℂ):ContDiffAt ℂ ω (fun q=>tipSq q k B) z:=by
  unfold tipSq
  have A:ContDiffAt ℂ ω (fun q:ℂ=>q•H2map B) z:=contDiffAt_id.smul contDiffAt_const
  have C:ContDiffAt ℂ ω (fun q:ℂ=>q^2•H4map B) z:=(contDiffAt_id.pow 2).smul contDiffAt_const
  have D:ContDiffAt ℂ ω (fun q:ℂ=>q^3•H6map B) z:=(contDiffAt_id.pow 3).smul contDiffAt_const
  exact (((A.add C).add D).const_smul _).sub (contDiffAt_const.mul (sourceMapSq_holo B z))
theorem uvSq_data_holo (B:Band) (k:ℝ) (src vev q:ℂ):OK (fun w=>uvDataSq (effSquare k w) k B src vev) q:=by
  have E:ContDiffAt ℂ ω (effSquare k) q:=(contDiffAt_id.pow 2).add contDiffAt_const
  refine ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const, (coefSq_holo B k _).comp q E,
    contDiffAt_const,contDiffAt_const,contDiffAt_const,?_⟩
  exact ((tipSq_holo B k _).comp q E).const_smul src
theorem uvSq_family (B:Band) (k:ℝ) (src vev q:ℂ):
    ∃σ:ℝ,ContDiffAt ℂ ω (fun w=>sol 4 σ (uvDataSq (effSquare k w) k B src vev)) q ∧
      ∀ᶠ w in 𝓝 q,Law 4 (uvDataSq (effSquare k w) k B src vev) (sol 4 σ (uvDataSq (effSquare k w) k B src vev)):=by
  exact family 4 _ q (uvSq_data_holo B k src vev q) (by norm_num [uvDataSq])
#print axioms uvDataSq_eq
#print axioms uvSq_family
end AdS5CFT4.Gauge.TensorMomentum
