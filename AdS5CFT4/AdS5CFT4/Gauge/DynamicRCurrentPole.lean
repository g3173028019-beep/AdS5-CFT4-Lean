import AdS5CFT4.Gauge.DynamicRCurrentFinitePartAnalytic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! Genuine homogeneous mixed-boundary relaxation zero in the
neutral thermal R-current channel. The analytical object is the
actual UV finite part of the radial Maxwell resolvent; no
postulated phenomenological conductivity function. Dimensionless
l=s L²/H and ε=e_b² L³/(16πG₅). -/
noncomputable section
namespace AdS5CFT4.Gauge.DynamicRCurrent
open Complex Filter Set
open AdS5CFT4.Gauge.RNVector.Hot
open BulkSound (S primitive extn)
open scoped Topology ContDiff

def neutral:Params:=⟨0,le_rfl,by norm_num⟩
theorem zero_beta:beta neutral=0:=by simp [beta,neutral]
theorem U_neutral(x:ℝ):U neutral x=1:=by simp [U,zero_beta]

def cond(l:ℂ):ℂ:=finiteZ neutral l 0/source neutral l

theorem center_cond:cond 0=1:=by
  have S0: slope neutral 0=0:=(center neutral).1
  have R(t:ℝ):rem neutral 0 t=0:=by simp [rem,wtS,S0,extn]
  unfold cond finiteZ
  simp_rw [R]
  simp [U_neutral,(center neutral).2.2]

theorem source_smooth(p:Params){l:ℂ}(hg:good p l):ContDiffAt ℂ ω (source p) l:=by
  unfold source
  have J:ContDiffAt ℂ ω (fun z=>profile p z) l:=by
    unfold profile
    exact contDiffAt_const.mul (contDiffAt_const.add
      (primitive.contDiff.contDiffAt.comp l (analytic_slope p hg)))
  exact (ContinuousMap.evalCLM ℂ VectorShear.zero).contDiff.contDiffAt.comp l J

theorem cond_smooth:ContDiffAt ℂ ω cond 0:=by
  unfold cond
  exact (finiteZ_analytic neutral).contDiffAt.div (source_smooth neutral (good0 neutral))
    (by rw [(center neutral).2.2];exact one_ne_zero)

abbrev Pars := ℂ × ℂ
def mixed(z:Pars):ℂ:=z.2+z.1*cond z.2
def tangent:(ℂ × ℂ)→L[ℂ]ℂ:=ContinuousLinearMap.snd ℂ ℂ ℂ+ContinuousLinearMap.fst ℂ ℂ ℂ

theorem mixed_deriv:HasStrictFDerivAt mixed tangent (0,0):=by
  have A:ContDiffAt ℂ ω (fun z:ℂ × ℂ=>cond z.2) (0,0):=
    cond_smooth.comp (0,0) (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contDiffAt
  have B:=A.hasStrictFDerivAt (A.differentiableAt (by simp)).hasFDerivAt (by simp)
  unfold mixed
  apply ((hasStrictFDerivAt_snd (𝕜:=ℂ) (p:=((0,0):ℂ × ℂ))).add
    ((hasStrictFDerivAt_fst (𝕜:=ℂ) (p:=((0,0):ℂ × ℂ))).mul B)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [tangent,center_cond]

theorem relaxation_branch:
    ∃ l:ℂ→ℂ,l 0=0 ∧ HasDerivAt l (-1) 0 ∧
      (∀ᶠ ε:ℂ in 𝓝 (0:ℂ),good neutral (l ε) ∧ source neutral (l ε)≠0 ∧
        l ε+ε*cond (l ε)=0) ∧
      ∀ᶠ z:Pars in 𝓝 (0,0),mixed z=0 ↔ l z.1=z.2:=by
  have D:=mixed_deriv
  let r:=ContinuousLinearMap.inr ℂ ℂ ℂ
  have R:tangent.comp r=ContinuousLinearMap.id ℂ ℂ:=by
    apply ContinuousLinearMap.ext
    intro z
    change z+0=z
    ring
  have inv:(tangent.comp r).IsInvertible:=R ▸ ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let l:=D.implicitFunctionOfProdDomain inv
  have T:Tendsto l (𝓝 0) (𝓝 0):=D.tendsto_implicitFunctionOfProdDomain inv
  have E:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have e0:mixed (0,0)=0:=by simp [mixed]
  have l0:l 0=0:=E.self_of_nhds.mp rfl
  have d:=D.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt l (-(tangent.comp r).inverse ∘L (tangent.comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) 0 at d
  rw [R,ContinuousLinearMap.inverse_id] at d
  have d':HasDerivAt l (-1) 0:=by
    apply d.hasFDerivAt.hasDerivAt.congr_deriv
    change -(0+1:ℂ)=_
    ring
  have path:Tendsto (fun u:ℂ=>(u,l u)) (𝓝 0) (𝓝 (0,0)):=tendsto_id.prodMk_nhds T
  have G:∀ᶠ z:Pars in 𝓝 (0,0),mixed z=0 ↔ l z.1=z.2:=
    E.mono fun z hz=>by simpa only [e0] using hz
  refine ⟨l,l0,d',?_,G⟩
  filter_upwards [T.eventually (small neutral),path.eventually G] with ε h q
  exact ⟨h.1,h.2.2.2,q.mpr rfl⟩

#print axioms cond_smooth
#print axioms mixed_deriv
#print axioms relaxation_branch
end AdS5CFT4.Gauge.DynamicRCurrent
