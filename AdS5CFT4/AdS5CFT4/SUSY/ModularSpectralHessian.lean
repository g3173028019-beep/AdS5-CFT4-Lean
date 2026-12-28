import AdS5CFT4.SUSY.ModularSpectralIsolation
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Genuine second differential of an isolated nonprotected
dimension under the actual modular map. The local differentiable
branch and duality are physical assumptions. The Hessian
transformation is derived by differentiating the actual first
derivative equality; the second derivative of the modular map
drops out because the selected dimension's gradient is zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Filter
open scoped Topology

abbrev Hess:=ℂ→L[ℝ](ℂ→L[ℝ]ℝ)

lemma tangent_diff {c:ℝ}{z:ℂ}(H:z+(c:ℂ)≠0):DifferentiableAt ℝ (tangent c) z:=by
  have A:DifferentiableAt ℝ (mob c) z:=(actual_real_jet H).differentiableAt
  have B:DifferentiableAt ℝ (fun w:ℂ=>(mob c w)^2) z:=A.pow 2
  have E:tangent c=(ContinuousLinearMap.mul ℝ ℂ)∘(fun w:ℂ=>(mob c w)^2):=by
    funext w
    change ContinuousLinearMap.mul ℝ ℂ (slope c w)=
      ContinuousLinearMap.mul ℝ ℂ ((mob c w)^2)
    have A:slope c w=(mob c w)^2:=by simp [slope,mob,inv_pow]
    rw [A]
  rw [E]
  exact (ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp z B

theorem derivative_covariance {c:ℝ}{z₀:ℂ}(H:z₀+(c:ℂ)≠0)
    (fixed:mob c z₀=z₀)(F:ℂ→ℝ)
    (diff:∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ F z)
    (W:F∘mob c =ᶠ[𝓝 z₀] F):
    fderiv ℝ F =ᶠ[𝓝 z₀] fun z=>(fderiv ℝ F (mob c z)).comp (tangent c z):=by
  have C:ContinuousAt (mob c) z₀:=(actual_real_jet H).continuousAt
  have D:∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ F (mob c z):=by
    have D':∀ᶠ w in 𝓝 (mob c z₀),DifferentiableAt ℝ F w:=by rwa [fixed]
    exact C.eventually D'
  have Z:∀ᶠ z in 𝓝 z₀,z+(c:ℂ)≠0:=
    (continuousAt_id.add continuousAt_const).eventually_ne H
  filter_upwards [W.eventuallyEq_nhds,D,Z] with z wz dz zz
  have M:=dz.hasFDerivAt.comp z (actual_real_jet zz)
  have A:fderiv ℝ (F∘mob c) z=fderiv ℝ F z:=wz.fderiv_eq
  exact A.symm.trans M.fderiv

theorem actual_hessian_covariance {c:ℝ}{z₀:ℂ}(H:z₀+(c:ℂ)≠0)
    (fixed:mob c z₀=z₀)(nontrivial:slope c z₀≠1)
    (F:ℂ→ℝ)(B:Hess)(D:DifferentiableAt ℝ F z₀)
    (Dnear:∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ F z)
    (D2:HasFDerivAt (fderiv ℝ F) B z₀)
    (W:F∘mob c =ᶠ[𝓝 z₀] F):
    ∀v w:ℂ,B (tangent c z₀ v) (tangent c z₀ w)=B v w:=by
  have G:=stationary H fixed nontrivial F _ D.hasFDerivAt W
  have Q:HasFDerivAt (fderiv ℝ F) B (mob c z₀):=by rw [fixed];exact D2
  have J:=Q.comp z₀ (actual_real_jet H)
  have K:=J.clm_comp (tangent_diff H).hasFDerivAt
  have E:=(K.congr_of_eventuallyEq (derivative_covariance H fixed F Dnear W)).unique D2
  intro v w
  have Z:=congrArg (fun L:Hess=>L v w) E
  change _ = B v w at Z
  simpa [fixed,G,ContinuousLinearMap.comp_apply] using Z

#print axioms derivative_covariance
#print axioms actual_hessian_covariance
end AdS5CFT4.SUSY.ModularSpectrum
