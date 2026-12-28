import AdS5CFT4.Moduli.D3EuclideanRicci
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Exact smooth Euclidean Schwarzschild–AdS5 bolt chart
with a common angle of period 2π and H-dependent surface gravity.
Unlike the singular radial coordinate, its Cartesian disk coefficients
are rational functions of H and x²+y²; the spherical factor is H²+s.
We subsequently differentiate this genuinely fixed smooth chart.
The previous independent D3 global Euclidean Einstein metric is reused. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
open AdS5CFT4.Moduli.Global (F mass FD temperature)
def D(L h:ℝ):ℝ:=L^2+2*h^2
def kappa(L h:ℝ):ℝ:=1/h+2*h/L^2
def radius(h s:ℝ):ℝ:=Real.sqrt (h^2+s)
def A(L h s:ℝ):ℝ:=L^2/(D L h+s)
def B(L h s:ℝ):ℝ:=L^2*h^2*(D L h+s)/((D L h)^2*(h^2+s))
def Ccoef(L h s:ℝ):ℝ:=L^2*(D L h*L^2-h^2*s)/((D L h+s)*(D L h)^2*(h^2+s))
theorem actual_kappa {L h:ℝ}(lp:0<L)(hp:0<h):kappa L h=D L h/(L^2*h):=by
  unfold kappa D;field_simp <;>ring
theorem surface_gravity {L h:ℝ}(lp:0<L)(hp:0<h):
    kappa L h=FD L (mass L h) h/2 ∧ kappa L h=2*Real.pi*temperature L h:=by
  unfold kappa FD mass temperature
  constructor <;>field_simp [Real.pi_ne_zero] <;>ring
theorem kappa_pos {L h:ℝ}(lp:0<L)(hp:0<h):0<kappa L h:=by unfold kappa;positivity
theorem d_pos {L:ℝ}(lp:0<L)(h:ℝ):0<D L h:=by unfold D;positivity
theorem r_sq {h s:ℝ}(hp:0<h)(sp:0≤s):(radius h s)^2=h^2+s:=
  Real.sq_sqrt (by positivity)
theorem r_pos {h s:ℝ}(hp:0<h)(sp:0≤s):0<radius h s:=Real.sqrt_pos.mpr (by positivity)
theorem actual_f {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):
    F L (mass L h) (radius h s)=s*(D L h+s)/(L^2*(h^2+s)):=by
  unfold F mass
  rw [r_sq hp sp]
  unfold D;field_simp [show h^2+s≠0 by positivity];ring
theorem A_pos {L h s:ℝ}(lp:0<L)(sp:0≤s):0<A L h s:=by unfold A D;positivity
theorem B_pos {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):0<B L h s:=by unfold B D;positivity
theorem A_B {L h s:ℝ}(lp:0<L)(hp:0<h)(sp:0≤s):B L h s+s*Ccoef L h s=A L h s:=by
  unfold A B Ccoef
  have dp:=d_pos lp h
  field_simp [dp.ne',show D L h+s≠0 by positivity,show h^2+s≠0 by positivity]
  unfold D;ring
theorem actual_radial_jet {h ρ:ℝ}(hp:0<h):
    HasDerivAt (fun t:ℝ=>radius h (t^2)) (ρ/radius h (ρ^2)) ρ:=by
  have E:0<h^2+ρ^2:=by positivity
  have J:HasDerivAt (fun t:ℝ=>h^2+t^2) (2*ρ) ρ:=by
    simpa using ((hasDerivAt_id' ρ).pow 2).const_add (h^2)
  unfold radius
  apply ((Real.hasDerivAt_sqrt E.ne').comp ρ J).congr_deriv
  change (1/(2*Real.sqrt (h^2+ρ^2)))*(2*ρ)=ρ/Real.sqrt (h^2+ρ^2)
  field_simp [show Real.sqrt (h^2+ρ^2)≠0 by positivity]
theorem actual_disk_pullback {L h ρ:ℝ}(lp:0<L)(hp:0<h)(rp:0<ρ):
    (deriv (fun t:ℝ=>radius h (t^2)) ρ)^2/F L (mass L h) (radius h (ρ^2))=A L h (ρ^2)∧
    F L (mass L h) (radius h (ρ^2))/(kappa L h)^2=ρ^2*B L h (ρ^2):=by
  have S:=r_sq hp (sq_nonneg ρ)
  have P:=r_pos hp (sq_nonneg ρ)
  have dp:=d_pos lp h
  rw [(actual_radial_jet hp).deriv,actual_f lp hp (sq_nonneg ρ),actual_kappa lp hp]
  unfold A B
  constructor
  · rw [div_pow,S]
    field_simp [rp.ne',dp.ne',show h^2+ρ^2≠0 by positivity,show D L h+ρ^2≠0 by positivity]
  · field_simp [dp.ne',show h^2+ρ^2≠0 by positivity] <;>ring
def cartMetric(L h x y U V:ℝ):ℝ:=
  B L h (x^2+y^2)*(U^2+V^2)+Ccoef L h (x^2+y^2)*(x*U+y*V)^2
theorem actual_cart_polar {L h ρ:ℝ}(lp:0<L)(hp:0<h)(θ dr dθ:ℝ):
    cartMetric L h (ρ*cos θ) (ρ*sin θ) (cos θ*dr-ρ*sin θ*dθ) (sin θ*dr+ρ*cos θ*dθ)=
    A L h (ρ^2)*dr^2+ρ^2*B L h (ρ^2)*dθ^2:=by
  have I:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*cos θ)^2+(ρ*sin θ)^2=ρ^2:=by linear_combination ρ^2*I
  have F:(cos θ*dr-ρ*sin θ*dθ)^2+(sin θ*dr+ρ*cos θ*dθ)^2=dr^2+ρ^2*dθ^2:=by
    linear_combination (dr^2+ρ^2*dθ^2)*I
  have G:ρ*cos θ*(cos θ*dr-ρ*sin θ*dθ)+ρ*sin θ*(sin θ*dr+ρ*cos θ*dθ)=ρ*dr:=by
    linear_combination ρ*dr*I
  unfold cartMetric
  rw [E,F,G]
  linear_combination dr^2*(A_B lp hp (sq_nonneg ρ))
def cartDet(L h x y:ℝ):ℝ:=
  (B L h (x^2+y^2)+Ccoef L h (x^2+y^2)*x^2)*(B L h (x^2+y^2)+Ccoef L h (x^2+y^2)*y^2)-
    (Ccoef L h (x^2+y^2)*x*y)^2
theorem actual_cart_det {L h:ℝ}(lp:0<L)(hp:0<h)(x y:ℝ):
    cartDet L h x y=A L h (x^2+y^2)*B L h (x^2+y^2)∧0<cartDet L h x y:=by
  have S:0≤x^2+y^2:=by positivity
  have E:cartDet L h x y=A L h (x^2+y^2)*B L h (x^2+y^2):=by
    unfold cartDet
    linear_combination B L h (x^2+y^2)*(A_B lp hp S)
  exact ⟨E, by rw [E];exact mul_pos (A_pos lp S) (B_pos lp hp S)⟩
theorem actual_bolt_metric_at_origin {L h:ℝ}(lp:0<L)(hp:0<h)(U V:ℝ):
    cartMetric L h 0 0 U V=L^2/(D L h)*(U^2+V^2):=by
  have E:=A_B lp hp (s:=0) (by norm_num)
  simp only [zero_mul,add_zero] at E
  simp [cartMetric,E,A]
#print axioms actual_disk_pullback
#print axioms actual_cart_polar
#print axioms actual_cart_det
#print axioms actual_bolt_metric_at_origin
end AdS5CFT4.Gauge.SphericalBolt
