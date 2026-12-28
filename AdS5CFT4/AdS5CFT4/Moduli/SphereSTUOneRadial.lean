import AdS5CFT4.Moduli.SphereSTUOneLogJet
import AdS5CFT4.Moduli.STUStaticRicci
/-! Spherical one-charge static Einstein / projected scalar radial
equations. The round unit-S³ warped-product Ricci correction is
+2 exp(−2W), i.e. +2/(r² f) after common exp(−2V) is removed.
Here we check every normalized radial equation using the true logarithmic
jets. The full noncommuting-frame Christoffel recheck can be independent. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real

def tempR(L m q r:ℝ):ℝ:=STU.temporal (U1 L m q r) (V1 L m q r) (W1 q r) (U2 L m q r)
def radR(L m q r:ℝ):ℝ:=STU.radial (U1 L m q r) (V1 L m q r) (W1 q r) (U2 L m q r) (W2 q r)
def spatR(L m q r:ℝ):ℝ:=STU.spatial (U1 L m q r) (V1 L m q r) (W1 q r) (W2 q r)+2/(r^2*f L m q r)
def EE(L m q r:ℝ):ℝ:=4*q*(m+q)/(r^2*(r^2+q)^2*f L m q r)
def PP(L m q r:ℝ):ℝ:=(H q r+2)/(L^2*f L m q r)
def KK(q r:ℝ):ℝ:=12*Z1 q r^2
def lapZ(L m q r:ℝ):ℝ:=Z2 q r+(U1 L m q r-V1 L m q r+3*W1 q r)*Z1 q r

theorem temp_equation{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    tempR L m q r= -4/3*PP L m q r-EE L m q r/3:=by
  have B:0<r^2+q:=by positivity
  unfold tempR STU.temporal U1 V1 W1 U2 A2 A1 Z1 Z2 PP EE H
  field_simp [Lp.ne',rp.ne',fp.ne',B.ne']
  unfold f
  field_simp [Lp.ne',rp.ne'] <;>ring

theorem spatial_equation{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    spatR L m q r= -4/3*PP L m q r+EE L m q r/6:=by
  have B:0<r^2+q:=by positivity
  unfold spatR STU.spatial U1 V1 W1 W2 A1 Z1 Z2 PP EE H
  field_simp [Lp.ne',rp.ne',fp.ne',B.ne']
  unfold f
  field_simp [Lp.ne',rp.ne'] <;>ring

theorem radial_equation_diff{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    radR L m q r-tempR L m q r=KK q r:=by
  have B:0<r^2+q:=by positivity
  unfold radR tempR STU.radial STU.temporal U1 V1 W1 U2 W2 A2 A1 KK Z1 Z2
  field_simp [Lp.ne',rp.ne',fp.ne',B.ne'] <;>ring

theorem first_scalar_log_equation{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    -4*lapZ L m q r=2/3*EE L m q r+8/3*(H q r-1)/(L^2*f L m q r):=by
  have B:0<r^2+q:=by positivity
  unfold lapZ U1 V1 W1 A1 Z1 Z2 EE H
  field_simp [Lp.ne',rp.ne',fp.ne',B.ne']
  unfold f
  field_simp [Lp.ne',rp.ne'] <;>ring
theorem other_scalar_log_equations{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    2*lapZ L m q r= -EE L m q r/3-4/3*(H q r-1)/(L^2*f L m q r):=by
  linear_combination -1/2*first_scalar_log_equation Lp qp rp fp

#print axioms temp_equation
#print axioms spatial_equation
#print axioms radial_equation_diff
#print axioms first_scalar_log_equation
end AdS5CFT4.Moduli.SphereSTUOne
