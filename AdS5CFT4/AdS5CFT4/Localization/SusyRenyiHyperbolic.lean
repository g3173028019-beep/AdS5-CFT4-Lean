import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! # Charged hyperbolic STU BPS branch
The independent physical input is the mass-zero k=-1 STU branch
of Huang–Zhou arXiv:1408.3393 §3–4; not the ordinary neutral
replica or planar charged black brane. Three dimensionless
Euclidean chemical amplitudes (1-1/q)u_i have nonnegative
simplex weights. The Lorentzian charges are imaginary.
Here derive the actual exterior and bolt equations for all q>0,
including q<1 where the harmonic poles' charges can be negative.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiHyperbolic

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  total : a+b+c=1

def x(q u:ℝ):ℝ:=1-u+u/q
def X(w:Weights)(q:ℝ):ℝ:=x q w.a*x q w.b*x q w.c
def pair(w:Weights)(q:ℝ):ℝ:=x q w.a*x q w.b+x q w.a*x q w.c+x q w.b*x q w.c
def rh(L:ℝ)(w:Weights)(q:ℝ):ℝ:=L*sqrt (X w q)
def kap(q u:ℝ):ℝ:=1/x q u-1
def charge(L:ℝ)(w:Weights)(q u:ℝ):ℝ:=kap q u*(rh L w q)^2
def harm(L:ℝ)(w:Weights)(q u r:ℝ):ℝ:=1+charge L w q u/r^2
def P(L:ℝ)(w:Weights)(q r:ℝ):ℝ:=harm L w q w.a r*harm L w q w.b r*harm L w q w.c r
def f(L:ℝ)(w:Weights)(q r:ℝ):ℝ:=r^2*P L w q r/L^2-1

theorem x_pos {q u:ℝ}(Q:0<q)(U0:0≤u)(U1:u≤1):0<x q u:=by
  unfold x
  by_cases E:u=0
  · simp [E]
  · have H:0<u/q:=div_pos (lt_of_le_of_ne U0 (Ne.symm E)) Q
    linarith
theorem ax {q:ℝ}(Q:0<q)(w:Weights):0<x q w.a:=x_pos Q w.a0 (by linarith [w.total,w.b0,w.c0])
theorem bx {q:ℝ}(Q:0<q)(w:Weights):0<x q w.b:=x_pos Q w.b0 (by linarith [w.total,w.a0,w.c0])
theorem cx {q:ℝ}(Q:0<q)(w:Weights):0<x q w.c:=x_pos Q w.c0 (by linarith [w.total,w.a0,w.b0])
theorem X_pos {q:ℝ}(Q:0<q)(w:Weights):0<X w q:=by unfold X;positivity [ax Q w,bx Q w,cx Q w]
theorem rh_pos {L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):0<rh L w q:=mul_pos L0 (sqrt_pos.mpr (X_pos Q w))
theorem rh_sq {q:ℝ}(Q:0<q)(L:ℝ)(w:Weights):(rh L w q)^2=L^2*X w q:=by
  unfold rh;rw [mul_pow,sq_sqrt (X_pos Q w).le]

theorem x_sum{q:ℝ}(Q:0<q)(w:Weights):
    x q w.a+x q w.b+x q w.c=2+1/q:=by
  have E:w.c=1-w.a-w.b:=by linarith [w.total]
  unfold x;rw [E];ring
theorem pair_expand {q:ℝ}(Q:0<q)(w:Weights):
    pair w q=1+2/q+(1-1/q)^2*(w.a*w.b+w.a*w.c+w.b*w.c):=by
  unfold pair x
  have E:w.c=1-w.a-w.b:=by linarith [w.total]
  rw [E];field_simp [Q.ne'];ring
theorem pair_gt {q:ℝ}(Q:0<q)(w:Weights):1<pair w q:=by
  rw [pair_expand Q w]
  have E:0≤(1-1/q)^2*(w.a*w.b+w.a*w.c+w.b*w.c):=by positivity [w.a0,w.b0,w.c0]
  have B:0<2/q:=by positivity
  linarith

theorem harm_rewrite {L q u r:ℝ}(R:r≠0)(U:x q u≠0)(w:Weights):
    harm L w q u r=1-(rh L w q/r)^2+(rh L w q/r)^2/x q u:=by
  unfold harm charge kap;field_simp [R,U];ring
theorem harm_pos {L q u r:ℝ}(L0:0<L)(Q:0<q)(U:0<x q u)(w:Weights)(R:rh L w q≤r):
    0<harm L w q u r:=by
  have H:=rh_pos L0 Q w
  have R0:=H.trans_le R
  have T:0<rh L w q/r:=div_pos H R0
  have B:rh L w q/r≤1:=(div_le_one R0).mpr R
  have C:(rh L w q/r)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr B) (show 0≤1+rh L w q/r by linarith)]
  rw [harm_rewrite R0.ne' U.ne' w]
  have A:0<(rh L w q/r)^2/x q u:=by positivity
  linarith
theorem horizon_harm {L q u:ℝ}(L0:0<L)(Q:0<q)(U:x q u≠0)(w:Weights):
    harm L w q u (rh L w q)=1/x q u:=by
  rw [harm_rewrite (rh_pos L0 Q w).ne' U w]
  simp [(rh_pos L0 Q w).ne']
theorem horizon_P {L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):P L w q (rh L w q)=1/X w q:=by
  unfold P X
  rw [horizon_harm L0 Q (ax Q w).ne',horizon_harm L0 Q (bx Q w).ne',horizon_harm L0 Q (cx Q w).ne']
  ring
theorem horizon_f {L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):f L w q (rh L w q)=0:=by
  unfold f;rw [horizon_P L0 Q w,rh_sq Q];field_simp [L0.ne',(X_pos Q w).ne'] <;>ring

def delta(L:ℝ)(w:Weights)(q r:ℝ):ℝ:=r^2/(rh L w q)^2-1
def poly(w:Weights)(q t:ℝ):ℝ:=1/q+(pair w q-1)*t+X w q*t^2
theorem poly_pos{q t:ℝ}(Q:0<q)(T:0≤t)(w:Weights):0<poly w q t:=by
  have A:0<1/q:=by positivity
  have B:0≤(pair w q-1)*t:=mul_nonneg (sub_nonneg.mpr (pair_gt Q w).le) T
  have C:0≤X w q*t^2:=by positivity [X_pos Q w]
  unfold poly;linarith
theorem exact_factor {L q r:ℝ}(L0:0<L)(Q:0<q)(R:0<r)(w:Weights):
    f L w q r=delta L w q r*poly w q (delta L w q r)/(1+delta L w q r)^2:=by
  have H:=rh_pos L0 Q w
  have A:=ax Q w;have B:=bx Q w;have C:=cx Q w
  have E:(rh L w q)^2=L^2*(x q w.a*x q w.b*x q w.c):=rh_sq Q L w
  have J:=x_sum Q w
  have D:1+delta L w q r=r^2/(rh L w q)^2:=by unfold delta;ring
  unfold f P harm charge kap poly pair
  rw [D]
  -- Use an independent dimensionless radial variable and the actual bolt normalization.
  have n:rh L w q≠0:=H.ne'
  unfold delta X
  generalize rh L w q=h at E n ⊢
  generalize x q w.a=a at E J A ⊢
  generalize x q w.b=b at E J B ⊢
  generalize x q w.c=c at E J C ⊢
  have j:1/q=a+b+c-2:=by linarith
  rw [j]
  field_simp [L0.ne',n,R.ne',A.ne',B.ne',C.ne']
  ring_nf
  simp only [show h^4=(h^2)^2 by ring,show h^6=(h^2)^3 by ring,show h^8=(h^2)^4 by ring,E]
  ring

theorem actual_exterior {L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q<r):
    0<f L w q r:=by
  have H:=rh_pos L0 Q w;have R0:=H.trans R
  have D:0<delta L w q r:=by
    unfold delta
    have E:(rh L w q)^2<r^2:=by nlinarith [mul_pos (sub_pos.mpr R) (add_pos R0 H)]
    exact sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos H)).mpr (by simpa using E))
  rw [exact_factor L0 Q R0 w];positivity [poly_pos Q D.le w]

#print axioms horizon_f
#print axioms actual_exterior
end AdS5CFT4.Localization.SusyRenyiHyperbolic
