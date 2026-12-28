import AdS5CFT4.Localization.GapLaguerreNeighbor
/-! # Exact rank differential residuals of the true finite Laguerre trace
The direct residual and derivative of the exchange residual agree.
All terms derive from independently proved Laguerre rank shifts, not
from equating a few low-rank values of the kernels.  N=n+2≥2.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.GapRank

def R(n:ℕ)(p c m:ℝ):ℝ:=(n+2:ℝ)*(n+1)*p-2*((n+2:ℝ)^2-1)*c+(n+2:ℝ)*(n+3)*m

def da(n:ℕ)(u:ℝ):ℝ:=a (n+3) u-a (n+1) u
def db(n:ℕ)(u:ℝ):ℝ:=b (n+3) u-b (n+1) u
def A2(n:ℕ)(u:ℝ):ℝ:=(AP (n+2)).derivative.derivative.eval u

theorem direct_algebra(n:ℕ)(u:ℝ):
    R n ((a (n+3) u)^2) ((a (n+2) u)^2) ((a (n+1) u)^2)-
    (u^2*((a (n+2) u)^2+4*a (n+2) u*b (n+2) u+2*(b (n+2) u)^2+
      2*a (n+2) u*A2 n u)+2*u*((a (n+2) u)^2+2*a (n+2) u*b (n+2) u))=
    -u*a (n+2) u*da n u:=by
  unfold R da
  rw [show n+3=(n+1)+2 by omega,a_plus (n+1) u,a_minus (n+1) u]
  have O:=b_ode (n+1) u
  change u*A2 n u+(u+2)*b (n+2) u=(↑(n+1):ℝ)*a (n+2) u at O
  push_cast at O ⊢
  field_simp [show (n:ℝ)+1+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity]
  linear_combination (norm:=ring_nf) -2*u*a (n+2) u*((n:ℝ)+2)^2*O

theorem exchange_algebra(n:ℕ)(u:ℝ):
    R n (s (n+3) u) (s (n+2) u) (s (n+1) u)-
      (u^2*((a (n+2) u)^2+2*a (n+2) u*b (n+2) u)+4*u*(a (n+2) u)^2+2*s (n+2) u)=
    -((1+u)*a (n+2) u*da n u+u*b (n+2) u*da n u+u*a (n+2) u*db n u):=by
  unfold R da db
  rw [show n+3=(n+2)+1 by omega,s_formula (n+2) u,s_formula (n+1) u,s_formula n u,
    b_plus (n+2) u,show n+2+1=(n+1)+2 by omega,a_plus (n+1) u,a_minus (n+1) u,b_minus (n+1) u]
  push_cast
  field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity,
    show (n:ℝ)+3≠0 by positivity,show (n:ℝ)+1+1≠0 by positivity,show (n:ℝ)+1+2≠0 by positivity,
    show (n:ℝ)+2+1≠0 by positivity]
  <;>ring
#print axioms direct_algebra
#print axioms exchange_algebra
end AdS5CFT4.Localization.GapRank
