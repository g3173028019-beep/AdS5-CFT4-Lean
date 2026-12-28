import AdS5CFT4.Gauge.JanusAxionMetric
/-! Exact finite resistance integral and smooth Dirichlet response on
the actual regular nonround-in-warp Janus chart. The endpoints are the
two asymptotic AdS5 boundary half-spaces (infinite proper distance),
not finite radial walls. The apparent metric diverges at endpoints;
the reciprocal physical kinetic weight extends there continuously. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusAxion
open AdS5CFT4.Protected.DilatonJanus Real Set MeasureTheory Filter
open scoped Topology Interval

def resistance(B:Branch)(p0:ℝ):ℝ:=∫x in -B.radius..B.radius,resistanceWeight B p0 x
theorem resistance_nonneg(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.closedDomain):
    0≤resistanceWeight B p0 x:=by
  unfold resistanceWeight
  exact mul_nonneg (div_nonneg (B.closed_y hx).1 (sqrt_nonneg _)) (exp_pos _).le
theorem resistance_integrable(B:Branch)(p0:ℝ):
    IntervalIntegrable (resistanceWeight B p0) volume (-B.radius) B.radius:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith [B.radius_pos])]
  intro x hx
  exact (resistance_cont B p0 hx).continuousWithinAt
theorem resistance_positive(B:Branch)(p0:ℝ):0<resistance B p0:=by
  unfold resistance
  apply intervalIntegral.integral_pos (by linarith [B.radius_pos])
  · intro x hx;exact (resistance_cont B p0 hx).continuousWithinAt
  · intro x hx;exact resistance_nonneg B p0 ⟨hx.1.le,hx.2⟩
  · exact ⟨0,B.inner_to_closed B.zero_inside,resistance_pos B p0 B.zero_inside⟩
def expDilaton(B:Branch)(p0 x:ℝ):ℝ:=exp (-2*phi B p0 x)
theorem exp_dilaton_jet(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.closedDomain):
    HasDerivAt (expDilaton B p0) (-2*B.c*resistanceWeight B p0 x) x:=by
  unfold expDilaton phi resistanceWeight
  apply ((((B.scalar_jet hx).const_add p0).const_mul (-2)).exp).congr_deriv
  unfold Branch.scalarSlope phi
  ring
theorem exact_resistance(B:Branch)(p0:ℝ)(hc:B.c≠0):
    resistance B p0=(expDilaton B p0 (-B.radius)-expDilaton B p0 B.radius)/(2*B.c):=by
  have D:(-B.radius:ℝ)≤B.radius:=by linarith [B.radius_pos]
  have C:ContinuousOn (expDilaton B p0) (Icc (-B.radius) B.radius):=by
    intro x hx;exact (exp_dilaton_jet B p0 hx).continuousAt.continuousWithinAt
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D C
    (fun x hx=>exp_dilaton_jet B p0 (B.inner_to_closed hx)) ((resistance_integrable B p0).const_mul (-2*B.c))
  rw [intervalIntegral.integral_const_mul] at E
  unfold resistance
  field_simp [hc]
  linarith
def partialR(B:Branch)(p0 x:ℝ):ℝ:=
  (expDilaton B p0 (-B.radius)-expDilaton B p0 x)/(2*B.c)
theorem partial_jet(B:Branch)(p0:ℝ)(hc:B.c≠0){x:ℝ}(hx:x∈B.closedDomain):
    HasDerivAt (partialR B p0) (resistanceWeight B p0 x) x:=by
  unfold partialR
  apply (((exp_dilaton_jet B p0 hx).const_sub (expDilaton B p0 (-B.radius))).div_const (2*B.c)).congr_deriv
  field_simp [hc] <;>ring
/-- Smooth profile in regular x chart; original physical axion
source values prescribed at the two endpoints. -/
def flux(B:Branch)(p0 l r:ℝ):ℝ:=(r-l)/resistance B p0
def profile(B:Branch)(p0 l r x:ℝ):ℝ:=l+flux B p0 l r*partialR B p0 x
theorem actual_profile_jet(B:Branch)(p0 l r:ℝ)(hc:B.c≠0){x:ℝ}(hx:x∈B.closedDomain):
    HasDerivAt (profile B p0 l r) (flux B p0 l r*resistanceWeight B p0 x) x:=by
  exact ((partial_jet B p0 hc hx).const_mul (flux B p0 l r)).const_add l
theorem endpoints(B:Branch)(p0 l r:ℝ)(hc:B.c≠0):
    profile B p0 l r (-B.radius)=l ∧ profile B p0 l r B.radius=r:=by
  have E:partialR B p0 B.radius=resistance B p0:=(exact_resistance B p0 hc).symm
  unfold profile flux
  constructor
  · simp [partialR]
  · rw [E];field_simp [(resistance_positive B p0).ne'] <;>ring
theorem actual_first_flux(B:Branch)(p0 l r:ℝ)(hc:B.c≠0){x:ℝ}(hx:x∈B.domain):
    weight B p0 x*deriv (profile B p0 l r) x=flux B p0 l r:=by
  rw [(actual_profile_jet B p0 l r hc (B.inner_to_closed hx)).deriv,←reciprocal_weight B p0 hx]
  field_simp [(weight_pos B p0 hx).ne']
theorem actual_dirichlet_equation(B:Branch)(p0 l r:ℝ)(hc:B.c≠0){x:ℝ}(hx:x∈B.domain):
    HasDerivAt (fun t=>weight B p0 t*deriv (profile B p0 l r) t) 0 x:=by
  have J:=hasDerivAt_const x (flux B p0 l r)
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact actual_first_flux B p0 l r hc ht
theorem proper_endpoint_sources(B:Branch)(p0 l r:ℝ)(hc:B.c≠0):
    Tendsto (profile B p0 l r) (𝓝[>] (-B.radius)) (𝓝 l) ∧
    Tendsto (profile B p0 l r) (𝓝[<] B.radius) (𝓝 r):=by
  have D:(-B.radius:ℝ)≤B.radius:=by linarith [B.radius_pos]
  have L:ContinuousAt (profile B p0 l r) (-B.radius):=(actual_profile_jet B p0 l r hc ⟨le_rfl,D⟩).continuousAt
  have R:ContinuousAt (profile B p0 l r) B.radius:=(actual_profile_jet B p0 l r hc ⟨D,le_rfl⟩).continuousAt
  constructor
  · simpa only [(endpoints B p0 l r hc).1] using L.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (-B.radius)))
  · simpa only [(endpoints B p0 l r hc).2] using R.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio B.radius))
#print axioms exact_resistance
#print axioms actual_dirichlet_equation
#print axioms proper_endpoint_sources
end AdS5CFT4.Gauge.JanusAxion
