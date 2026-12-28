import AdS5CFT4.Protected.EqualScalarExchangeInvariant
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
/-! The actual invariant scalar differential operator, not simply
a polynomial ansatz. Its derivative coefficients are measured
from the original AdS5 radial and four Cartesian directions.
The exact range v∈(0,1] was proved in the preceding leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact Extreme

lemma u_as_pair(a b:E4):uPair a b=tracePair 1 a b:=by
 funext z X
 rw [pair_shape_all,pow_one]

lemma v_vert(a b X:E4){z:ℝ}(hz:0<z):
 ContDiffAt ℝ 2 (fun w=>vPair a b w X) z:=by
 unfold vPair
 rw [u_as_pair]
 exact contDiffAt_const.mul (pair_vert _ _ _ _ hz)
lemma v_horiz(a b X:E4){z:ℝ}(hz:0<z)(i:Fin 4):
 ContDiffAt ℝ 2 (onLine (vPair a b) z X i) 0:=by
 unfold vPair
 rw [u_as_pair]
 exact contDiffAt_const.mul (pair_horiz _ _ _ _ hz i)

lemma lap_u(a b X:E4){z:ℝ}(hz:0<z):
 lap5 (uPair a b) z X= -4*uPair a b z X-4*dist a b^2*(uPair a b z X)^2:=by
 have E:=actual_basis 1 1 a b X hz
 unfold op massSq denominator at E
 rw [←u_as_pair,pair_shape_all] at E
 norm_num at E
 linarith

lemma lap_u2(a b X:E4){z:ℝ}(hz:0<z):
 lap5 (fun w v=>(uPair a b w v)^2) z X= -16*dist a b^2*(uPair a b z X)^3:=by
 have E:=actual_basis 1 2 a b X hz
 have H:tracePair 2 a b=fun w v=>(uPair a b w v)^2:=by funext w v;exact pair_shape_all _ _ _ _ _
 unfold op massSq denominator at E
 rw [H,pair_shape_all] at E
 norm_num at E
 linarith

lemma lap_v(a b X:E4){z:ℝ}(hz:0<z):
 lap5 (vPair a b) z X= -4*vPair a b z X*(1+vPair a b z X):=by
 unfold vPair
 rw [MixedExchange.Bulk.actual_lap_scale,lap_u _ _ _ hz]
 ring

lemma lap_v2(a b X:E4){z:ℝ}(hz:0<z):
 lap5 (fun w v=>(vPair a b w v)^2) z X= -16*(vPair a b z X)^3:=by
 unfold vPair
 have H:(fun w v=>(dist a b^2*uPair a b w v)^2)=fun w v=>(dist a b^2)^2*(uPair a b w v)^2:=by funext w v;ring
 rw [H,MixedExchange.Bulk.actual_lap_scale,lap_u2 _ _ _ hz]
 ring

theorem cross_v(a b X:E4){z:ℝ}(hz:0<z):
 cross5 (vPair a b) (vPair a b) z X=4*(vPair a b z X)^2*(1-vPair a b z X):=by
 have E:=lap_product (vPair a b) (vPair a b) z X
   (v_vert _ _ _ hz) (v_vert _ _ _ hz) (v_horiz _ _ _ hz) (v_horiz _ _ _ hz)
 have H:(fun t u=>vPair a b t u*vPair a b t u)=(fun t u=>(vPair a b t u)^2):=by funext t u;ring
 rw [H,lap_v2 _ _ _ hz,lap_v _ _ _ hz] at E
 linarith [show vPair a b z X*(-4*vPair a b z X*(1+vPair a b z X))=
    -4*(vPair a b z X)^2*(1+vPair a b z X) by ring]

lemma chain2(f g:ℝ→ℝ)(x:ℝ)(hf:ContDiffAt ℝ 2 f (g x))(hg:ContDiffAt ℝ 2 g x):
 deriv (deriv (fun t=>f (g t))) x=
 (deriv g x)^2*deriv (deriv f) (g x)+deriv (deriv g) x*deriv f (g x):=by
 change deriv (deriv (f ∘ g)) x=_
 simpa [iteratedDeriv_succ,iteratedDeriv_one,smul_eq_mul] using iteratedDeriv_scomp_two hf hg

lemma lap_chain(F:ℝ→E4→ℝ)(f:ℝ→ℝ)(z:ℝ)(X:E4)
 (hf:ContDiffAt ℝ 2 f (F z X))
 (hv:ContDiffAt ℝ 2 (fun w=>F w X) z)
 (hh:∀i,ContDiffAt ℝ 2 (onLine F z X i) 0):
 lap5 (fun w v=>f (F w v)) z X=
 deriv (deriv f) (F z X)*cross5 F F z X+deriv f (F z X)*lap5 F z X:=by
 have H(i:Fin 4):deriv (deriv (onLine (fun w v=>f (F w v)) z X i)) 0=
   (deriv (onLine F z X i) 0)^2*deriv (deriv f) (F z X)+
   deriv (deriv (onLine F z X i)) 0*deriv f (F z X):=by
   have hf':ContDiffAt ℝ 2 f (onLine F z X i 0):=by rwa [lines_at]
   have E:=chain2 f (onLine F z X i) 0 hf' (hh i)
   rwa [lines_at] at E
 have P:deriv (fun w=>f (F w X)) z=deriv f (F z X)*deriv (fun w=>F w X) z:=
   deriv_comp z (hf.differentiableAt (by decide)) (hv.differentiableAt (by decide))
 unfold lap5 cross5
 rw [chain2 _ _ _ hf hv,P]
 simp_rw [H,pow_two,Finset.sum_add_distrib,←Finset.sum_mul]
 ring

theorem actual_invariant_lap(a b X:E4){z:ℝ}(hz:0<z)(f:ℝ→ℝ)
 (hf:ContDiffAt ℝ 2 f (vPair a b z X)):
 lap5 (fun w v=>f (vPair a b w v)) z X=
 4*(vPair a b z X)^2*(1-vPair a b z X)*deriv (deriv f) (vPair a b z X)-
 4*vPair a b z X*(1+vPair a b z X)*deriv f (vPair a b z X):=by
 rw [lap_chain _ _ _ _ hf (v_vert _ _ _ hz) (v_horiz _ _ _ hz),cross_v _ _ _ hz,lap_v _ _ _ hz]
 ring

#print axioms actual_invariant_lap
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
