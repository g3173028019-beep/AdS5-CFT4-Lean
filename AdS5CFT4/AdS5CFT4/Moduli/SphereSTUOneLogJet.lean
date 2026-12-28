import AdS5CFT4.Moduli.SphereSTUOneGeometry
/-! Logarithmic metric and constrained scalar jets of the actual
one-charge spherical exterior. They are separated from the field
equation polynomial reductions, so no unproved derivative is
inserted into the curvature. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def Z(q r:ℝ):ℝ:=log (H q r)/6
def U(L m q r:ℝ):ℝ:=log (f L m q r)/2-2*Z q r
def V(L m q r:ℝ):ℝ:= -log (f L m q r)/2+Z q r
def W(q r:ℝ):ℝ:=log r+Z q r
def Z1(q r:ℝ):ℝ:= -q/(3*r*(r^2+q))
def Z2(q r:ℝ):ℝ:=q*(3*r^2+q)/(3*r^2*(r^2+q)^2)
def A1(L m q r:ℝ):ℝ:=(m/r^3+r/L^2)/f L m q r
def A2(L m q r:ℝ):ℝ:=(-3*m/r^4+1/L^2)/f L m q r-2*A1 L m q r^2
def U1(L m q r:ℝ):ℝ:=A1 L m q r-2*Z1 q r
def V1(L m q r:ℝ):ℝ:= -A1 L m q r+Z1 q r
def W1(q r:ℝ):ℝ:=1/r+Z1 q r
def U2(L m q r:ℝ):ℝ:=A2 L m q r-2*Z2 q r
def V2(L m q r:ℝ):ℝ:= -A2 L m q r+Z2 q r
def W2(q r:ℝ):ℝ:= -1/r^2+Z2 q r

theorem z1_jet{q r:ℝ}(qp:0≤q)(rp:0<r):HasDerivAt (Z q) (Z1 q r) r:=by
  apply (((H_jet q rp).log (H_pos qp rp).ne').div_const 6).congr_deriv
  unfold Z1 H
  field_simp [rp.ne',show r^2+q≠0 by positivity,(H_pos qp rp).ne'] <;>ring

theorem z2_jet{q r:ℝ}(qp:0≤q)(rp:0<r):HasDerivAt (Z1 q) (Z2 q r) r:=by
  have B:0<r^2+q:=by positivity
  have D:HasDerivAt (fun t:ℝ=>3*t*(t^2+q)) (3*(r^2+q)+6*r^2) r:=by
    apply ((((hasDerivAt_id' r).const_mul 3).fun_mul ((hasDerivAt_pow 2 r).add_const q))).congr_deriv
    ring
  apply ((hasDerivAt_const r (-q)).fun_div D (by positivity)).congr_deriv
  unfold Z2
  field_simp [rp.ne',B.ne'] <;>ring

theorem a1_jet{L m q r:ℝ}(rp:0<r)(fp:0<f L m q r):
    HasDerivAt (fun t=>log (f L m q t)/2) (A1 L m q r) r:=by
  apply (((f_jet L m q rp).log fp.ne').div_const 2).congr_deriv
  unfold A1;ring

theorem a2_jet{L m q r:ℝ}(rp:0<r)(fp:0<f L m q r):
    HasDerivAt (A1 L m q) (A2 L m q r) r:=by
  have D:HasDerivAt (fun t:ℝ=>m/t^3+t/L^2) (-3*m/r^4+1/L^2) r:=by
    apply (((hasDerivAt_const r m).fun_div (hasDerivAt_pow 3 r) (pow_ne_zero 3 rp.ne')).add ((hasDerivAt_id' r).div_const (L^2))).congr_deriv
    field_simp [rp.ne'] <;>ring
  apply (D.fun_div (f_jet L m q rp) fp.ne').congr_deriv
  unfold A2 A1
  field_simp [fp.ne'] <;>ring

theorem U_jet{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r):HasDerivAt (U L m q) (U1 L m q r) r:=
  (a1_jet rp fp).sub ((z1_jet qp rp).const_mul 2)
theorem V_jet{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r):HasDerivAt (V L m q) (V1 L m q r) r:=by
  convert (a1_jet rp fp).neg.add (z1_jet qp rp) using 1
  · funext t;unfold V;dsimp;ring
  · rfl
theorem W_jet{q r:ℝ}(qp:0≤q)(rp:0<r):HasDerivAt (W q) (W1 q r) r:=by
  change HasDerivAt (fun t=>log t+Z q t) (1/r+Z1 q r) r
  convert ((hasDerivAt_id' r).log rp.ne').add (z1_jet qp rp) using 1
  all_goals first | rfl | (funext t;rfl) | simp [one_div]

theorem U1_jet{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r):HasDerivAt (U1 L m q) (U2 L m q r) r:=
  (a2_jet rp fp).sub ((z2_jet qp rp).const_mul 2)
theorem V1_jet{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r):HasDerivAt (V1 L m q) (V2 L m q r) r:=
  (a2_jet rp fp).neg.add (z2_jet qp rp)
theorem W1_jet{q r:ℝ}(qp:0≤q)(rp:0<r):HasDerivAt (W1 q) (W2 q r) r:=by
  convert (hasDerivAt_inv rp.ne').add (z2_jet qp rp) using 1
  · funext t;unfold W1;simp [one_div]
  · unfold W2;ring

theorem true_log_metric{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    exp (2*U L m q r)= -timeCoeff L m q r ∧
    exp (2*V L m q r)=radialCoeff L m q r ∧
    exp (2*W q r)=radiusSq q r:=by
  have E:R q r=exp (Z q r):=rfl
  have E2:exp (2*Z q r)=R q r^2:=by rw [E,←exp_nat_mul];norm_num
  have E4:exp (4*Z q r)=R q r^4:=by rw [E,←exp_nat_mul];norm_num
  constructor
  · unfold U timeCoeff
    rw [show 2*(log (f L m q r)/2-2*Z q r)=log (f L m q r)-4*Z q r by ring,exp_sub,exp_log fp,E4]
    ring
  · constructor
    · unfold V radialCoeff
      rw [show 2*(-log (f L m q r)/2+Z q r)=2*Z q r-log (f L m q r) by ring,exp_sub,exp_log fp,E2]
    · unfold W radiusSq
      rw [show 2*(log r+Z q r)=2*log r+2*Z q r by ring,exp_add,E2,two_mul,exp_add,exp_log rp]
      ring

#print axioms U_jet
#print axioms W1_jet
#print axioms true_log_metric
end AdS5CFT4.Moduli.SphereSTUOne
