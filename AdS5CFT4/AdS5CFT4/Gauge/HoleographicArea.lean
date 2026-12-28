import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! True parametrized codimension-two spatial area in a
Lorentz-invariant five-dimensional domain wall. The two transverse
worldvolume coordinates are genuine spectators. This is the
reparametrization-invariant line area used for differential
entropy, not the gauge-fixed graph area previously used for
strip c-functions. See Myers–Rao–Sugishita arXiv:1403.3416. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Matrix
open scoped BigOperators

def gram(a x r:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![r^2+exp (2*a)*x^2,0,0;0,exp (2*a),0;0,0,exp (2*a)]
def radicand(a x r:ℝ):ℝ:=r^2+exp (2*a)*x^2
def speed(a x r:ℝ):ℝ:=sqrt (radicand a x r)
def area(a x r:ℝ):ℝ:=exp (2*a)*speed a x r
def px(a x r:ℝ):ℝ:=exp (4*a)*x/speed a x r
def pr(a x r:ℝ):ℝ:=exp (2*a)*r/speed a x r
def pa(a x r:ℝ):ℝ:=2*area a x r+exp (4*a)*x^2/speed a x r

theorem true_area_measure(a x r:ℝ):
    sqrt ((gram a x r).det)=area a x r:=by
  rw [gram,Matrix.det_fin_three]
  norm_num
  unfold area speed radicand
  rw [show (r^2+exp (2*a)*x^2)*exp (2*a)*exp (2*a)=(exp (2*a))^2*(r^2+exp (2*a)*x^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]

theorem speed_positive(a x r:ℝ)(h:x≠0∨r≠0):0<speed a x r:=by
  unfold speed radicand
  apply sqrt_pos.mpr
  rcases h with h|h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (exp_pos _) (sq_pos_of_ne_zero h))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (mul_nonneg (exp_pos _).le (sq_nonneg _))

theorem momentum_homogeneity(a x r c:ℝ)(h:0<c):
    area a (c*x) (c*r)=c*area a x r∧
    px a (c*x) (c*r)=px a x r∧pr a (c*x) (c*r)=pr a x r:=by
  have S:speed a (c*x) (c*r)=c*speed a x r:=by
    unfold speed radicand
    rw [show (c*r)^2+exp (2*a)*(c*x)^2=c^2*(r^2+exp (2*a)*x^2) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq h.le]
  unfold area px pr
  rw [S]
  constructor
  · ring
  constructor
  · by_cases z:speed a x r=0
    · simp [z]
    · field_simp [h.ne',z] <;>ring
  · by_cases z:speed a x r=0
    · simp [z]
    · field_simp [h.ne',z] <;>ring

theorem true_euler_homogeneous(a x r:ℝ)(h:0<speed a x r):
    px a x r*x+pr a x r*r=area a x r:=by
  have S:(speed a x r)^2=radicand a x r:=sq_sqrt (by unfold radicand;positivity)
  have E:exp (4*a)=(exp (2*a))^2:=by rw [sq,←exp_add];congr 1;ring
  unfold area px pr
  rw [E]
  field_simp [h.ne']
  rw [S];unfold radicand;ring

theorem true_directional_area {A X R:ℝ→ℝ}{q ad xd rd:ℝ}
    (D:HasDerivAt A ad q)(E:HasDerivAt X xd q)(F:HasDerivAt R rd q)
    (h:0<speed (A q) (X q) (R q)):
    HasDerivAt (fun y=>area (A y) (X y) (R y))
      (pa (A q) (X q) (R q)*ad+px (A q) (X q) (R q)*xd+
        pr (A q) (X q) (R q)*rd) q:=by
  have W:=((D.const_mul 2).exp)
  have N:HasDerivAt (fun y=>radicand (A y) (X y) (R y))
      (2*R q*rd+2*ad*exp (2*A q)*(X q)^2+2*exp (2*A q)*X q*xd) q:=by
    unfold radicand
    apply ((F.pow 2).add (W.mul (E.pow 2))).congr_deriv
    simp;ring
  have hp:0<radicand (A q) (X q) (R q):=by
    by_contra! Z
    unfold speed at h
    rw [sqrt_eq_zero_of_nonpos Z] at h
    exact (lt_irrefl 0) h
  have J:HasDerivAt (fun y=>speed (A y) (X y) (R y)) _
      q:=(Real.hasDerivAt_sqrt hp.ne').comp q N
  unfold area
  apply (W.mul J).congr_deriv
  have ht:exp (4*A q)=(exp (2*A q))^2:=by rw [sq,←exp_add];congr 1;ring
  unfold pa px pr area speed
  rw [ht]
  field_simp [show sqrt (radicand (A q) (X q) (R q))≠0 from h.ne']
  ring

#print axioms true_area_measure
#print axioms true_euler_homogeneous
#print axioms true_directional_area
end AdS5CFT4.Gauge.Holeography
