import AdS5CFT4.Gauge.RindlerBoost
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! The true positive radial/boost wedge of the AdS5 hyperboloid is
covered by these coordinates. This is a real inverse construction,
not only a pointwise metric analogy to a massless topological black hole. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real
theorem h_reconstruction {r:ℝ}{X:HAmbient}(rp:0<r)(xp:0<X 0)(Q:hQuad X= -r^2):
    hEmbed r (log (X 0/r)) (X 2/X 0) (X 3/X 0)=X:=by
  have H:exp (log (X 0/r))=X 0/r:=exp_log (div_pos xp rp)
  have D:exp (-log (X 0/r))=r/X 0:=by
    rw [exp_neg,H,inv_div]
  have Q': -(X 0*X 1)+(X 2)^2+(X 3)^2= -r^2:=by simpa [hQuad] using Q
  ext i
  fin_cases i
  · simp [hEmbed,H];field_simp [rp.ne']
  · simp [hEmbed,H,D]
    field_simp [rp.ne',xp.ne']
    linear_combination Q'
  · simp [hEmbed,H];field_simp [rp.ne',xp.ne']
  · simp [hEmbed,H];field_simp [rp.ne',xp.ne']
theorem boost_reconstruction {R:ℝ}{X:BAmbient}(rp:0<R)(p:|X 0|<X 1)(Q:boostQuad X=R^2):
    boostEmbed R (log ((X 1+X 0)/R))=X:=by
  have lin:=abs_lt.mp p
  have A:0<X 1+X 0:=by linarith [lin.1]
  have B:0<X 1-X 0:=sub_pos.mpr lin.2
  have H:exp (log ((X 1+X 0)/R))=(X 1+X 0)/R:=exp_log (div_pos A rp)
  have Q': (X 1+X 0)*(X 1-X 0)=R^2:=by unfold boostQuad at Q;linear_combination Q
  have D:exp (-log ((X 1+X 0)/R))=(X 1-X 0)/R:=by
    rw [exp_neg,H,inv_div]
    apply (div_eq_div_iff A.ne' rp.ne').mpr
    linarith [Q']
  ext i
  fin_cases i <;>simp [boostEmbed,Real.sinh_eq,Real.cosh_eq,H,D] <;>field_simp [rp.ne'] <;>ring
theorem wedge_onto {L:ℝ}(lp:0<L)(X:HAmbient)(Y:BAmbient)(xp:0<X 0)
    (P:|Y 0|<Y 1)(Q:hQuad X+boostQuad Y= -L^2):
    ∃r s y z t:ℝ,L<r ∧ hEmbed r s y z=X ∧ boostEmbed (boostRadius L r) (t/L)=Y:=by
  have D:0<boostQuad Y:=by
    unfold boostQuad
    have F:=abs_lt.mp P
    nlinarith [mul_pos (show 0<Y 1+Y 0 by linarith [F.1]) (sub_pos.mpr F.2)]
  let r:=sqrt (L^2+boostQuad Y)
  have rpos:0<r:=sqrt_pos.mpr (by positivity)
  have r2:r^2=L^2+boostQuad Y:=sq_sqrt (by positivity)
  have rp:L<r:=by nlinarith [sq_nonneg (r-L)]
  let s:=log (X 0/r)
  let R:=boostRadius L r
  have Rpos:0<R:=radius_pos lp rp
  have R2:R^2=boostQuad Y:=by unfold R;rw [radius_sq lp rp,r2];ring
  let t:=L*log ((Y 1+Y 0)/R)
  refine ⟨r,s,X 2/X 0,X 3/X 0,t,rp,h_reconstruction rpos xp (by linarith [Q,r2]),?_⟩
  have A:t/L=log ((Y 1+Y 0)/R):=by unfold t;field_simp [lp.ne']
  rw [A]
  exact boost_reconstruction Rpos P R2.symm
theorem inside_wedge {L r:ℝ}(lp:0<L)(rp:L<r)(s y z t:ℝ):
    0<hEmbed r s y z 0 ∧ |boostEmbed (boostRadius L r) (t/L) 0|<boostEmbed (boostRadius L r) (t/L) 1:=by
  simp [hEmbed,boostEmbed,abs_mul,abs_of_pos (radius_pos lp rp)]
  refine ⟨mul_pos (lp.trans rp) (exp_pos _),?_⟩
  apply mul_lt_mul_of_pos_left _ (radius_pos lp rp)
  have c:=cosh_pos (t/L)
  apply abs_lt.mpr
  have E:=cosh_sq_sub_sinh_sq (t/L)
  constructor <;>nlinarith [sq_nonneg (cosh (t/L)+sinh (t/L)),sq_nonneg (cosh (t/L)-sinh (t/L))]
#print axioms h_reconstruction
#print axioms boost_reconstruction
#print axioms wedge_onto
end AdS5CFT4.Gauge.Rindler
