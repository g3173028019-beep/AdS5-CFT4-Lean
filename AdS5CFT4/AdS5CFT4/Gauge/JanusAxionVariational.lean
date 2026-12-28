import AdS5CFT4.Gauge.JanusAxionAction
/-! The selected Dirichlet solution minimizes the actual quadratic
radial action, not merely an asserted stationary profile. Competitors
are continuous at both endpoints, differentiable inside, with
integrable derivative and actual finite weighted action. The square
completion uses only the true fixed source and original flux.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusAxion
open AdS5CFT4.Protected.DilatonJanus Real Set MeasureTheory
open scoped Topology Interval

def generalAction(B:Branch)(p0 κ:ℝ)(V:ℝ→ℝ):ℝ:=
  κ/2*(∫x in -B.radius..B.radius,weight B p0 x*(V x)^2)
def remainder(B:Branch)(p0 l r:ℝ)(V:ℝ→ℝ)(x:ℝ):ℝ:=
  weight B p0 x*(V x-flux B p0 l r*resistanceWeight B p0 x)^2
theorem actual_square(B:Branch)(p0 l r:ℝ)(V:ℝ→ℝ){x:ℝ}(hx:x∈B.domain):
    remainder B p0 l r V x=
      weight B p0 x*(V x)^2-2*flux B p0 l r*V x+(flux B p0 l r)^2*resistanceWeight B p0 x:=by
  unfold remainder
  rw [←reciprocal_weight B p0 hx]
  field_simp [(weight_pos B p0 hx).ne']
  <;>ring

theorem actual_dirichlet_minimum(B:Branch)(p0 κ l r:ℝ)(V F:ℝ→ℝ)
    (hc:B.c≠0)(hk:0≤κ)
    (C:ContinuousOn F B.closedDomain)
    (d:∀x∈B.domain,HasDerivAt F (V x) x)
    (hl:F (-B.radius)=l)(hr:F B.radius=r)
    (Iv:IntervalIntegrable V volume (-B.radius) B.radius)
    (Ia:IntervalIntegrable (fun x=>weight B p0 x*(V x)^2) volume (-B.radius) B.radius):
    action B p0 κ l r≤generalAction B p0 κ V:=by
  have D:(-B.radius:ℝ)≤B.radius:=by linarith [B.radius_pos]
  have Vint:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D C (fun x hx=>d x hx) Iv
  rw [hl,hr] at Vint
  let H:=fun x=>weight B p0 x*(V x)^2-2*flux B p0 l r*V x+
      (flux B p0 l r)^2*resistanceWeight B p0 x
  have I:IntervalIntegrable H volume (-B.radius) B.radius:=
    (Ia.sub (Iv.const_mul _)).add ((resistance_integrable B p0).const_mul _)
  have N:0≤∫x in -B.radius..B.radius,H x:=by
    rw [intervalIntegral.integral_of_le D,integral_Ioc_eq_integral_Ioo]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    change 0≤H x
    have R:0≤remainder B p0 l r V x:=mul_nonneg (weight_pos B p0 hx).le (sq_nonneg _)
    rwa [actual_square B p0 l r V hx] at R
  unfold H at N
  rw [intervalIntegral.integral_add (Ia.sub (Iv.const_mul _)) ((resistance_integrable B p0).const_mul _),
    intervalIntegral.integral_sub Ia (Iv.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,Vint] at N
  change 0≤(∫x in -B.radius..B.radius,weight B p0 x*(V x)^2)-
    2*flux B p0 l r*(r-l)+(flux B p0 l r)^2*resistance B p0 at N
  have E:2*flux B p0 l r*(r-l)-(flux B p0 l r)^2*resistance B p0=
    (r-l)^2/resistance B p0:=by
    unfold flux;field_simp [(resistance_positive B p0).ne'];ring
  rw [actual_on_shell B p0 κ l r hc,generalAction]
  rw [mul_div_assoc,←E]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
#print axioms actual_square
#print axioms actual_dirichlet_minimum
end AdS5CFT4.Gauge.JanusAxion
