import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! Recovery reconstruction: actual round S⁵ metric
dθ²+sin²θ dφ²+cos²θ g(S³). The axial Killing covector is gφφ dφ.
For any θ-dependent axial covector f dφ, the Riemannian Hodge
operator δd has coefficient −sin²θ/w·∂θ(w/sin²θ·∂θ f),
where w=sinθ cos³θ is the original volume factor. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real
def oneForm (θ:ℝ):ℝ:=sin θ^2
def angularVolume (θ:ℝ):ℝ:=sin θ * cos θ^3
def axisHodge (f:ℝ→ℝ)(θ:ℝ):ℝ:=
 -sin θ^2/angularVolume θ * deriv (fun t=>angularVolume t/sin t^2 * deriv f t) θ
def hodge (θ:ℝ):ℝ:=axisHodge oneForm θ
lemma oneForm_deriv(θ:ℝ):HasDerivAt oneForm (2*sin θ*cos θ) θ:=by
 unfold oneForm
 apply ((hasDerivAt_sin θ).pow 2).congr_deriv
 ring
lemma weighted_deriv {θ:ℝ}(hs:sin θ≠0):
 HasDerivAt (fun t=>angularVolume t/sin t^2 * deriv oneForm t)
 (-8*cos θ^3*sin θ) θ:=by
 have e:∀ᶠ t in nhds θ,sin t≠0:=continuous_sin.continuousAt.eventually_ne hs
 have h: (fun t=>angularVolume t/sin t^2*deriv oneForm t)=ᶠ[nhds θ] (fun t=>2*cos t^4):=by
  filter_upwards [e] with t ht
  rw [(oneForm_deriv t).deriv];unfold angularVolume;field_simp [ht] <;> ring
 have g:=((hasDerivAt_cos θ).pow 4).const_mul 2
 apply (g.congr_of_eventuallyEq h).congr_deriv
 ring
theorem vector_angular {θ:ℝ}(hs:sin θ≠0)(hc:cos θ≠0):hodge θ=8*oneForm θ:=by
 rw [hodge,axisHodge,(weighted_deriv hs).deriv];unfold angularVolume oneForm
 field_simp [hs,hc] <;> ring
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.vector_angular
