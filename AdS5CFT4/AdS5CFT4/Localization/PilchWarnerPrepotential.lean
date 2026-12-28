import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
/-! # Actual finite-rank one-loop probe prepotential Hessian
The real imaginary-part prepotential of arXiv:1901.02835 Eq.(2.3),
with θ=C₀=0 and constant branch on the real domain u−a_i>M>0.
Its actual second derivative yields the logarithmic shifted-root
coupling in Eq.(2.6). This expression is the classical plus
one-loop selected probe input, not a proof of the full quantum
prepotential or of instanton suppression.
-/
open Real Finset Filter
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerPrepotential

def h(t:ℝ):ℝ:=t^2*log (t^2)
def h1(t:ℝ):ℝ:=2*t*log (t^2)+2*t
def h2(t:ℝ):ℝ:=2*log (t^2)+6
def root(M a u:ℝ):ℝ:=2*h (u-a)-h (u-a-M)-h (u-a+M)
def root1(M a u:ℝ):ℝ:=2*h1 (u-a)-h1 (u-a-M)-h1 (u-a+M)
def root2(M a u:ℝ):ℝ:=2*h2 (u-a)-h2 (u-a-M)-h2 (u-a+M)
def pairLog(M a u:ℝ):ℝ:=log ((u-a)^2/((u-a)^2-M^2))
def prepotential {N:ℕ}(lam M:ℝ)(a:Fin N→ℝ)(u:ℝ):ℝ:=
  2*π*N/lam*u^2+ (∑i,root M (a i) u)/(8*π)

theorem hD {t:ℝ}(T:0<t):HasDerivAt h (h1 t) t:=by
  have F:=((hasDerivAt_id t).pow 2).log (pow_ne_zero 2 T.ne')
  have H:=((hasDerivAt_id t).pow 2).fun_mul F
  apply H.congr_deriv
  simp only [h1,id_eq,Pi.pow_apply,Nat.cast_ofNat,pow_one]
  field_simp [T.ne'] <;>ring

theorem h1D {t:ℝ}(T:0<t):HasDerivAt h1 (h2 t) t:=by
  have F:=((hasDerivAt_id t).pow 2).log (pow_ne_zero 2 T.ne')
  have H:=(((hasDerivAt_id t).const_mul 2).fun_mul F).fun_add ((hasDerivAt_id t).const_mul 2)
  apply H.congr_deriv
  simp only [h2,id_eq,Pi.pow_apply,Nat.cast_ofNat,pow_one]
  field_simp [T.ne'] <;>ring

theorem rootD {M a u:ℝ}(M0:0<M)(U:M<u-a):HasDerivAt (root M a) (root1 M a u) u:=by
  have A:0<u-a:=by linarith
  have B:0<u-a-M:=by linarith
  have C:0<u-a+M:=by linarith
  have F:=(hD A).comp u ((hasDerivAt_id u).sub_const a)
  have G:=(hD B).comp u (((hasDerivAt_id u).sub_const a).sub_const M)
  have H:=(hD C).comp u (((hasDerivAt_id u).sub_const a).add_const M)
  unfold root root1
  simpa [Function.comp_def] using ((F.const_mul 2).fun_sub G).fun_sub H

theorem root1D {M a u:ℝ}(M0:0<M)(U:M<u-a):HasDerivAt (root1 M a) (root2 M a u) u:=by
  have A:0<u-a:=by linarith
  have B:0<u-a-M:=by linarith
  have C:0<u-a+M:=by linarith
  have F:=(h1D A).comp u ((hasDerivAt_id u).sub_const a)
  have G:=(h1D B).comp u (((hasDerivAt_id u).sub_const a).sub_const M)
  have H:=(h1D C).comp u (((hasDerivAt_id u).sub_const a).add_const M)
  unfold root1 root2
  simpa [Function.comp_def] using ((F.const_mul 2).fun_sub G).fun_sub H

theorem root_log {M a u:ℝ}(M0:0<M)(U:M<u-a):root2 M a u=4*pairLog M a u:=by
  have A:0<u-a:=by linarith
  have B:0<u-a-M:=by linarith
  have C:0<u-a+M:=by linarith
  have D:(u-a)^2-M^2=(u-a-M)*(u-a+M):=by ring
  unfold root2 h2 pairLog
  rw [D,log_div (pow_ne_zero 2 A.ne') (mul_pos B C).ne',log_mul B.ne' C.ne']
  simp only [log_pow,Nat.cast_ofNat]
  ring

theorem prepotential_D {N:ℕ}{lam M:ℝ}{a:Fin N→ℝ}{u:ℝ}(M0:0<M)(U:∀i,M<u-a i):
    HasDerivAt (prepotential lam M a) (4*π*N/lam*u+(∑i,root1 M (a i) u)/(8*π)) u:=by
  have H:=((hasDerivAt_id u).pow 2).const_mul (2*π*N/lam)
  have J:= (HasDerivAt.fun_sum (u:=univ) (fun i _ ↦rootD M0 (U i))).div_const (8*π)
  unfold prepotential
  apply (H.fun_add J).congr_deriv
  simp only [Nat.cast_ofNat,pow_one,mul_one,id_eq]
  ring

theorem actual_hessian {N:ℕ}{lam M:ℝ}{a:Fin N→ℝ}{u:ℝ}(M0:0<M)(U:∀i,M<u-a i):
    deriv (deriv (prepotential lam M a)) u=
      4*π*N/lam+(∑i,pairLog M (a i) u)/(2*π):=by
  have H:HasDerivAt (fun t ↦4*π*N/lam*t+(∑i,root1 M (a i) t)/(8*π))
      (4*π*N/lam+(∑i,root2 M (a i) u)/(8*π)) u:=by
    simpa using ((hasDerivAt_id u).const_mul (4*π*N/lam) |>.fun_add
      ((HasDerivAt.fun_sum (u:=univ) (fun i _ ↦root1D M0 (U i))).div_const (8*π)))
  have E:deriv (prepotential lam M a)=ᶠ[𝓝 u]
      (fun t ↦4*π*N/lam*t+(∑i,root1 M (a i) t)/(8*π)):=by
    have J:∀ᶠ t in 𝓝 u,∀i:Fin N,M<t-a i:=by
      rw [Filter.eventually_all]
      intro i
      exact lt_mem_nhds (by linarith [U i] : M+a i<u) |>.mono (fun t T ↦by linarith)
    filter_upwards [J] with t T
    exact (prepotential_D M0 T).deriv
  rw [Filter.EventuallyEq.deriv_eq E,H.deriv]
  simp_rw [root_log M0 (U _)]
  rw [←Finset.mul_sum]
  field_simp [pi_ne_zero] <;>ring

theorem log_pair_bounds {q:ℝ}(Q:0≤q)(P:q<1):
    q≤ -log (1-q) ∧ -log (1-q)-q≤q^2/(1-q):=by
  have H:0<1-q:=by linarith
  have L:=log_le_sub_one_of_pos H
  have J:=log_le_sub_one_of_pos (inv_pos.2 H)
  rw [log_inv] at J
  constructor
  · linarith
  · apply (le_div_iff₀ H).2
    have E:(1-q)⁻¹*(1-q)=1:=inv_mul_cancel₀ H.ne'
    nlinarith only [mul_le_mul_of_nonneg_right J H.le,E]

#print axioms actual_hessian
#print axioms log_pair_bounds
end AdS5CFT4.Localization.PilchWarnerPrepotential
