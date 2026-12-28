import AdS5CFT4.SUSY.ModularSpectralIsolation
import AdS5CFT4.Perturbative.HHLMarginalWard
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual finite-coupling consequence for a normalized
nonprotected heavy state at an isolated modular fixed point.
Independent annular CFT Ward theorem removes logarithmic
contact freedom. Its physical insertion hypothesis is an
explicit input here; no nonperturbative Konishi identification.
The original log-lam source sign is that of HHLMarginalWard. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Filter
open AdS5CFT4.Perturbative.HHL
open AdS5CFT4.Protected.Witten (E4)
open scoped Topology

def ymTau (x N lam:ℝ):ℂ:=(x:ℂ)+(4*Real.pi*N/lam:ℝ)*Complex.I
def selfLambda (N y:ℝ):ℝ:=4*Real.pi*N/y

lemma actual_self_coupling (x N y:ℝ)(hN:0<N)(hy:0<y):
    ymTau x N (selfLambda N y)=((x:ℂ)+y*Complex.I):=by
  unfold ymTau selfLambda
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero,hN.ne',hy.ne']

lemma ymTau_diff (x N lam:ℝ)(H:lam≠0):DifferentiableAt ℝ (ymTau x N) lam:=by
  have J:DifferentiableAt ℝ (fun l:ℝ=>4*Real.pi*N/l) lam:=
    (differentiableAt_const (4*Real.pi*N) : DifferentiableAt ℝ (fun _ : ℝ=>4*Real.pi*N) lam).div differentiableAt_id H
  have K:HasFDerivAt (fun l:ℝ=>(l:ℂ)) Complex.ofRealCLM (4*Real.pi*N/lam):=
    Complex.ofRealCLM.hasFDerivAt
  unfold ymTau
  exact (differentiableAt_const (x:ℂ): DifferentiableAt ℝ (fun _ :ℝ=>(x:ℂ)) lam).add ((K.differentiableAt.comp lam J).mul_const Complex.I)

lemma stationary_path {F:ℂ→ℝ}{z₀:ℂ}(G:HasFDerivAt F (0:ℂ→L[ℝ]ℝ) z₀)
    {p:ℝ→ℂ}{lam:ℝ}(H:p lam=z₀)(D:DifferentiableAt ℝ p lam):
    HasDerivAt (F∘p) 0 lam:=by
  have K:HasFDerivAt F (0:ℂ→L[ℝ]ℝ) (p lam):=by rw [H];exact G
  have J:=K.comp lam D.hasFDerivAt
  simpa using J.hasDerivAt

/-- Both the θ and the log-lam tangent insertion channels can
use any genuine differentiable curve through the fixed point. -/
theorem marginal_zero {a b:E4}(B:b≠a)
    {F:ℂ→ℝ}{z₀:ℂ}(G:HasFDerivAt F (0:ℂ→L[ℝ]ℝ) z₀)
    {p:ℝ→ℂ}{lam C O:ℝ}(P:p lam=z₀)(D:DifferentiableAt ℝ p lam)
    {offset:ℝ→ℝ}(N:HasDerivAt offset O lam)
    (W:Tendsto (wardError a b offset (F∘p) lam C) atTop (𝓝 0)):C=0:=by
  have E:=(marginal_diagonal_iff B N (stationary_path G P D)).1 W
  simpa using E

lemma i_coupling {N:ℝ}(hN:0<N):ymTau 0 N (4*Real.pi*N)=Complex.I:=by
  simpa [selfLambda] using actual_self_coupling 0 N 1 hN (by norm_num)

lemma rho_coupling {N:ℝ}(hN:0<N):
    ymTau (1/2) N (selfLambda N (Real.sqrt 3/2))=rho:=by
  rw [actual_self_coupling (1/2) N (Real.sqrt 3/2) hN (by positivity)]
  apply Complex.ext <;>simp [rho_re,rho_im,Complex.mul_re,Complex.mul_im] <;>norm_num

theorem S_marginal_zero {a b:E4}(B:b≠a){N:ℝ}(hN:0<N)
    (F:ℂ→ℝ)(D:DifferentiableAt ℝ F Complex.I)
    (dual:F∘mob 0 =ᶠ[𝓝 Complex.I] F)
    {offset:ℝ→ℝ}{O C:ℝ}(Ojet:HasDerivAt offset O (4*Real.pi*N))
    (W:Tendsto (wardError a b offset (F∘ymTau 0 N) (4*Real.pi*N) C) atTop (𝓝 0)):C=0:=by
  have Z:=S_stationary F _ D.hasFDerivAt dual
  have J:HasFDerivAt F (0:ℂ→L[ℝ]ℝ) Complex.I:=by simpa [Z] using D.hasFDerivAt
  exact marginal_zero B J (i_coupling hN) (ymTau_diff _ _ _ (by positivity:4*Real.pi*N≠0)) Ojet W

#print axioms actual_self_coupling
#print axioms marginal_zero
#print axioms S_marginal_zero
end AdS5CFT4.SUSY.ModularSpectrum
