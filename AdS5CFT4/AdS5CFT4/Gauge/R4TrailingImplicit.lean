import AdS5CFT4.Gauge.R4TrailingFrame
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! Actual local implicit worldsheet horizon of the corrected
string-frame metric, near γ=0 for fixed 0<v<1. The first variation
is derived from a strict Fréchet derivative of the true horizon
obstruction. No extrapolation to a uniform ultrarelativistic limit
or additional orders in γ. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real Filter Set
open scoped Topology ContDiff
def d(v:ℝ):ℝ:=1-v^2
def obstruction(v:ℝ)(z:ℝ×ℝ):ℝ:=v^2-horizonRatio z.1 z.2
def tangent(v:ℝ): (ℝ×ℝ)→L[ℝ]ℝ:=
    ContinuousLinearMap.snd ℝ ℝ ℝ-(2*v^2*k (d v)) • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem horizon_center(v:ℝ):obstruction v (0,d v)=0:=by simp [obstruction,horizonRatio,d]
theorem actual_obstruction_deriv (v:ℝ):
    HasStrictFDerivAt (obstruction v) (tangent v) (0,d v):=by
  have K:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>k z.2) (0,d v):=by unfold k a b;fun_prop
  have DK:=K.hasStrictFDerivAt (K.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have Dγ:=hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=((0:ℝ),d v))
  have DY:=hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=((0:ℝ),d v))
  unfold obstruction horizonRatio
  apply (((DY.const_sub 1).mul ((Dγ.const_mul 2).mul DK).exp).const_sub (v^2)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [tangent,d]
  ring

theorem actual_horizon_branch {v:ℝ}(hp:0<v)(hv:v<1):
    ∃Y:ℝ→ℝ,Y 0=d v ∧ HasDerivAt Y (2*v^2*k (d v)) 0 ∧
      (∀ᶠ γ in 𝓝 (0:ℝ),Y γ∈Ioo (0:ℝ) 1 ∧ horizonRatio γ (Y γ)=v^2) ∧
      ∀ᶠ z:ℝ×ℝ in 𝓝 (0,d v),obstruction v z=0 ↔ Y z.1=z.2:=by
  have D:=actual_obstruction_deriv v
  let r:=ContinuousLinearMap.inr ℝ ℝ ℝ
  have R:(tangent v).comp r=ContinuousLinearMap.id ℝ ℝ:=by
    apply ContinuousLinearMap.ext
    intro z;simp [tangent,r]
  have inv:((tangent v).comp r).IsInvertible:=R ▸ ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let Y:=D.implicitFunctionOfProdDomain inv
  have T:Tendsto Y (𝓝 0) (𝓝 (d v)):=D.tendsto_implicitFunctionOfProdDomain inv
  have C:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have e0:=horizon_center v
  have Y0:Y 0=d v:=C.self_of_nhds.mp rfl
  have D0:=D.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt Y (-((tangent v).comp r).inverse ∘L ((tangent v).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 0 at D0
  rw [R,ContinuousLinearMap.inverse_id] at D0
  have YJ:HasDerivAt Y (2*v^2*k (d v)) 0:=by
    apply D0.hasFDerivAt.hasDerivAt.congr_deriv
    simp [tangent]
  have path:Tendsto (fun γ:ℝ=>(γ,Y γ)) (𝓝 0) (𝓝 (0,d v)):=tendsto_id.prodMk_nhds T
  have G:∀ᶠ z:ℝ×ℝ in 𝓝 (0,d v),obstruction v z=0 ↔ Y z.1=z.2:=
    C.mono (fun z hz=>by simpa only [e0] using hz)
  have h0:0<d v:=by unfold d;nlinarith [mul_pos hp (sub_pos.mpr hv)]
  have h1:d v<1:=by unfold d;nlinarith [sq_pos_of_pos hp]
  refine ⟨Y,Y0,YJ,?_,G⟩
  filter_upwards [T.eventually (Ioo_mem_nhds h0 h1),path.eventually G] with γ h eq
  exact ⟨h,sub_eq_zero.mp (eq.mpr rfl) |>.symm⟩
#print axioms actual_obstruction_deriv
#print axioms actual_horizon_branch
end AdS5CFT4.Gauge.R4Trailing
