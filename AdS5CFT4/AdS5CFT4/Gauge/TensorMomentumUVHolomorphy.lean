import AdS5CFT4.Gauge.TensorMomentumUVData
import AdS5CFT4.Gauge.ShearComplexMatchAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! Analytic UV family with the actual thermal nonzero-k correction.
The auxiliary effective root can be chosen holomorphically in the
open right half-plane: q²+k² avoids the logarithmic slit for real k.
The physical counterterms depend only on its square. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology ContDiff
def effSquare (k:ℝ) (q:ℂ):ℂ:=q^2+(k:ℂ)^2
theorem eff_slit (k:ℝ) {q:ℂ} (h:0<q.re):effSquare k q∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  by_cases e:q.im=0
  · left;unfold effSquare;rw [pow_two,Complex.add_re,Complex.mul_re,e,mul_zero,sub_zero]
    have K:((k:ℂ)^2).re=k^2:=by norm_num [pow_two,Complex.mul_re]
    rw [K];nlinarith [sq_nonneg k]
  · right;unfold effSquare
    have K:((k:ℂ)^2).im=0:=by norm_num [pow_two,Complex.mul_im]
    rw [pow_two,Complex.add_im,Complex.mul_im,K,add_zero]
    have E:q.re*q.im+q.im*q.re=2*q.re*q.im:=by ring
    rw [E];exact mul_ne_zero (mul_ne_zero (by norm_num) h.ne') e
def effRoot (k:ℝ) (q:ℂ):ℂ:=Complex.exp (Complex.log (effSquare k q)/2)
theorem effRoot_sq (k:ℝ) {q:ℂ} (h:0<q.re):effRoot k q^2=q^2+(k:ℂ)^2:=by
  unfold effRoot
  rw [pow_two,←Complex.exp_add,show Complex.log (effSquare k q)/2+Complex.log (effSquare k q)/2=Complex.log (effSquare k q) by ring]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (eff_slit k h))
theorem effRoot_holo (k:ℝ) {q:ℂ} (h:0<q.re):ContDiffAt ℂ ω (effRoot k) q:=by
  have A:ContDiffAt ℂ ω (effSquare k) q:=(contDiffAt_id.pow 2).add contDiffAt_const
  exact (((Complex.contDiffAt_log (eff_slit k h)).comp q A).div_const 2).cexp
def kCoefCorr (k:ℝ) (B:Band):S:=
  complexMap (fun t=>(B.a:ℂ)^2*(k:ℂ)^2*(uvR B t:ℂ)^4/(uvF B t:ℂ)^2)
   (by
    have r:=Complex.continuous_ofReal.comp (uvR_cont B)
    have f:=Complex.continuous_ofReal.comp (uvF_cont B)
    exact (continuous_const.mul (r.pow 4)).div (f.pow 2) (fun t=>pow_ne_zero _ (ofReal_ne_zero.mpr (uvF_pos B t).ne')))
def kTipCorr (k:ℝ) (B:Band):S:=
  complexMap (fun t=>((t:ℝ):ℂ)*(B.a:ℂ)^2*(k:ℂ)^2/(uvF B t:ℂ)^2)
    (by
      have f:=Complex.continuous_ofReal.comp (uvF_cont B)
      have t:Continuous (fun t:Seg=>((t:ℝ):ℂ)):=Complex.continuous_ofReal.comp continuous_subtypeVal
      exact ((t.mul continuous_const).mul continuous_const).div (f.pow 2) (fun t=>pow_ne_zero _ (ofReal_ne_zero.mpr (uvF_pos B t).ne')))
def kSource2 (B:Band):S:=realMap (fun t=>(uvR B t)^2) ((uvR_cont B).pow 2)
def kSource4log (B:Band):S:=realMap (fun t=>(uvR B t)^3*rlog (uvR B t)) (((uvR_cont B).pow 3).mul (rlog_cont.comp (uvR_cont B)))
def kSourceMap (e:ℂ) (B:Band):S:=
  complexMap (fun t=>sourceC e (uvR B t)) ((sourceC_cont e).comp (uvR_cont B))
theorem sourceK_map (e:ℂ) (B:Band):
    kSourceMap e B=ContinuousMap.const _ 1+alphaC e•kSource2 B+betaC e•kSource4log B:=by
  ext t;change sourceC e (uvR B t)=1+alphaC e*((uvR B t)^2:ℝ)+betaC e*((uvR B t)^3*rlog (uvR B t):ℝ)
  unfold sourceC;push_cast;ring
theorem sourceK_holo (B:Band) (e:ℂ):ContDiffAt ℂ ω (fun z=>kSourceMap z B) e:=by
  simp_rw [sourceK_map]
  exact (contDiffAt_const.add ((alpha_holo e).smul contDiffAt_const)).add ((beta_holo e).smul contDiffAt_const)
theorem coefK_map (e:ℂ) (k:ℝ) (B:Band):
    complexMap (uvCoefK e k B) (uvCoefK_cont e k B)=
    complexMap (uvCoefCC e B) (uvCoefCC_cont e B)-kCoefCorr k B:=by ext t;rfl
theorem tipK_map (e:ℂ) (k:ℝ) (B:Band):
    complexMap (uvHK e k B) (uvHK_cont e k B)=
      complexMap (uvHC e B) (uvHC_cont e B)-kTipCorr k B*kSourceMap e B:=by ext t;rfl
theorem coefK_holo (B:Band) (k:ℝ) (e:ℂ):
    ContDiffAt ℂ ω (fun z=>complexMap (uvCoefK z k B) (uvCoefK_cont z k B)) e:=by
  simp_rw [coefK_map];exact (coef_holo B e).sub contDiffAt_const
theorem tipK_holo (B:Band) (k:ℝ) (e:ℂ):
    ContDiffAt ℂ ω (fun z=>complexMap (uvHK z k B) (uvHK_cont z k B)) e:=by
  simp_rw [tipK_map]
  exact (tip_holo B e).sub (contDiffAt_const.mul (sourceK_holo B e))
theorem uv_dataK_holo (B:Band) (k:ℝ) (src vev:ℂ) {q:ℂ} (h:0<q.re):
    OK (fun z=>uvDataK (effRoot k z) k B src vev) q:=by
  have E:=effRoot_holo k h
  refine ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const,?_,contDiffAt_const,contDiffAt_const,contDiffAt_const,?_⟩
  · exact (coefK_holo B k _).comp q E
  · exact (((tipK_holo B k _).comp q E)).const_smul src
theorem uv_K_holomorphic_family (B:Band) (k:ℝ) (src vev:ℂ) {q:ℂ} (h:0<q.re):
    ∃σ:ℝ,ContDiffAt ℂ ω (fun z=>sol 4 σ (uvDataK (effRoot k z) k B src vev)) q ∧
      ∀ᶠ z in 𝓝 q,Law 4 (uvDataK (effRoot k z) k B src vev) (sol 4 σ (uvDataK (effRoot k z) k B src vev)):=by
  exact family 4 _ q (uv_dataK_holo B k src vev h) (by norm_num [uvDataK])
#print axioms effRoot_sq
#print axioms uv_K_holomorphic_family
end AdS5CFT4.Gauge.TensorMomentum
