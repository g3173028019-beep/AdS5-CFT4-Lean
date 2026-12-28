import AdS5CFT4.Gauge.ChaosStarDirections
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! # A simple resolved shooting zero produces a true nearby branch
The singular blowdown (e,r)↦(w,k²) is never inverted at the origin:
IFT is applied to the actual determinant in the resolved variables.
This lemma itself is conditional on a determinant and its center law. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune
open Complex Filter Set
open scoped Topology ContDiff
abbrev Params := ℂ × ℂ
theorem resolved_IFT {D:Params→ℂ} {b K:ℂ} (k:K≠0) (C:ContDiffAt ℂ ω D (0,b))
    (E:∀ᶠ t:ℂ in 𝓝 b,D (0,t)=K*(t-b)):
    ∃r:ℂ→ℂ,r 0=b ∧ DifferentiableAt ℂ r 0 ∧
    (∀ᶠ e:ℂ in 𝓝 0,D (e,r e)=0) ∧ (∀ᶠ z:Params in 𝓝 (0,b),D z=0 ↔ r z.1=z.2):=by
  let F:Params→ℂ:=fun z=>D z/K
  have fc:ContDiffAt ℂ ω F (0,b):=C.div_const K
  let P:=fderiv ℂ F (0,b)
  have df:HasStrictFDerivAt F P (0,b):=fc.hasStrictFDerivAt (fc.differentiableAt (by simp)).hasFDerivAt (by simp)
  let R:ℂ→L[ℂ]Params:=ContinuousLinearMap.inr ℂ ℂ ℂ
  have H:HasFDerivAt (fun t:ℂ=>F (0,t)) (P.comp R) b:=df.hasFDerivAt.comp b (R.hasFDerivAt (x:=b))
  have ne:∀ᶠ t:ℂ in 𝓝 b,F (0,t)=t-b:=E.mono (fun t h=>by unfold F;rw [h];field_simp [k])
  have id:HasFDerivAt (fun t:ℂ=>F (0,t)) (ContinuousLinearMap.id ℂ ℂ) b:=((hasFDerivAt_id b).sub_const b).congr_of_eventuallyEq ne
  have p:P.comp R=ContinuousLinearMap.id ℂ ℂ:=H.unique id
  have inv:(P.comp R).IsInvertible:=by rw [p];exact ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let g:=df.implicitFunctionOfProdDomain inv
  have Z:F (0,b)=0:=by rw [ne.self_of_nhds,sub_self]
  have e:=df.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have t:=df.eventually_apply_implicitFunctionOfProdDomain inv
  refine ⟨g,(e.self_of_nhds.mp rfl), (df.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).hasFDerivAt.differentiableAt,?_,?_⟩
  · filter_upwards [t] with x h;rw [Z] at h;exact (div_eq_zero_iff.mp h).resolve_right k
  · filter_upwards [e] with z h;rw [Z] at h;simpa [F,k] using h
#print axioms resolved_IFT
end AdS5CFT4.Gauge.Chaos.Detune
