import AdS5CFT4.Gauge.RDiffusionResolvent
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # The complex zero-source Maxwell pole branch
The two-endpoint integral equation determines the joint complex zero of the
regular Maxwell obstruction, not the boundary constitutive law. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Filter Set
open BulkSound (S)
open RadialMoment (weighted)
open scoped Topology ContDiff

def tangent:RPars→L[ℂ] ℂ:=ContinuousLinearMap.snd ℂ ℂ ℂ+(1/2:ℂ)•ContinuousLinearMap.fst ℂ ℂ ℂ

theorem ev_deriv : HasStrictFDerivAt (fun z:RPars=>ev z.2 z.1) tangent (0,0) := by
  obtain ⟨w,u,_⟩:=sm (z:=(0,0)) center.2.2.2
  have a:ContDiffAt ℂ ω (fun z:RPars=>1+weighted 1 (W z.2 z.1)) (0,0):=by fun_prop
  have b:ContDiffAt ℂ ω (fun z:RPars=>weighted 1 (Q z.2 z.1)) (0,0):=by fun_prop
  have ad:=a.hasStrictFDerivAt (a.differentiableAt (by simp)).hasFDerivAt (by simp)
  have bd:=b.hasStrictFDerivAt (b.differentiableAt (by simp)).hasFDerivAt (by simp)
  simp_rw [ev_decompose]
  apply (((hasStrictFDerivAt_snd (𝕜:=ℂ) (p:=((0,0):RPars))).mul ad).add
    ((hasStrictFDerivAt_fst (𝕜:=ℂ) (p:=((0,0):RPars))).mul bd)).congr_fderiv
  apply ContinuousLinearMap.ext;intro t
  change ((0:ℂ)*_+(1+weighted 1 (W 0 0))*t.2)+(0*_+weighted 1 (Q 0 0)*t.1)=t.2+(1/2:ℂ)*t.1
  rw [center.1,center.2.1,map_zero,RadialMoment.weighted_one];norm_num

/-- Physical p=k²L⁴/H², l=sL²/H. The separate nonvanishing density
observable excludes a pure gauge normalizable mode. -/
theorem branch_exists :
    ∃ l:ℂ→ℂ,l 0=0 ∧ HasDerivAt l (-1/2) 0 ∧
      (∀ᶠ p in 𝓝 (0:ℂ),regular (l p) p ∧ ev (l p) p=0 ∧ Q (l p) p VectorShear.zero≠0) ∧
      ∀ᶠ z:RPars in 𝓝 (0,0),ev z.2 z.1=0 ↔ l z.1=z.2 := by
  have F:=ev_deriv
  let r:=ContinuousLinearMap.inr ℂ ℂ ℂ
  have ir:tangent.comp r=ContinuousLinearMap.id ℂ ℂ:=by apply ContinuousLinearMap.ext;intro t;change t+(1/2:ℂ)*0=t;ring
  have inv:(tangent.comp r).IsInvertible:=ir ▸ ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let l:=F.implicitFunctionOfProdDomain inv
  have T:Tendsto l (𝓝 0) (𝓝 0):=F.tendsto_implicitFunctionOfProdDomain inv
  have E:=F.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have l0:l 0=0:=E.self_of_nhds.mp rfl
  have dv:=F.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt l (-(tangent.comp r).inverse ∘L (tangent.comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) 0 at dv
  rw [ir,ContinuousLinearMap.inverse_id] at dv
  have d:HasDerivAt l (-1/2) 0:=by apply dv.hasFDerivAt.hasDerivAt.congr_deriv;change -((0:ℂ)+1/2*1)=_;ring
  have path:Tendsto (fun p:ℂ=>(p,l p)) (𝓝 0) (𝓝 (0,0)):=tendsto_id.prodMk_nhds T
  have u:ContinuousAt (fun z:RPars=>Q z.2 z.1 VectorShear.zero) (0,0):=
    (ContinuousMap.evalCLM ℂ VectorShear.zero).continuous.continuousAt.comp (sm (z:=(0,0)) center.2.2.2).2.1.continuousAt
  have n:Q 0 0 VectorShear.zero≠0:=by rw [center.2.1];exact one_ne_zero
  have e:∀ᶠ z:RPars in 𝓝 (0,0),ev z.2 z.1=0 ↔ l z.1=z.2:=by
    filter_upwards [E] with z h;simpa only [center.2.2.1] using h
  refine ⟨l,l0,d,?_,e⟩
  filter_upwards [path.eventually unit_near,path.eventually e,path.eventually (u.eventually_ne n)] with p ok eq nz
  exact ⟨ok,eq.mpr rfl,nz⟩
#print axioms branch_exists
end AdS5CFT4.Gauge.RDiff
