import AdS5CFT4.Gauge.ThermalCubicSource
/-! Actual local scalar three-leg contact readout with physical
gravitational normalization. At tree level and fixed boundary
sources, the on-shell third derivative is the cubic vertex on the
linear solutions (stationary quadratic variational prescription is
an external physical input here, not a reconstructed nonlinear BVP).
We explicitly evaluate the direct cubic action and its source jets.
The selected source is the canonical SO(5)-invariant 20′ orientation. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Set MeasureTheory Filter
open scoped Interval Topology
def vertex(h G:ℝ):ℝ:=Vjet 3 0/(6*(16*π*G))
def action3(h G s:ℝ):ℝ:=
  vertex h G*(∫x in (0:ℝ)..1,sqrt (euclideanMetric h (radius h x)).det*
    (-radiusD h x)*(s*unitField h x)^3)
def coefficient(h G:ℝ):ℝ:=vertex h G*π^3/(256*h^2)*contactNumber
def jet1(h G s:ℝ):ℝ:=3*coefficient h G*s^2
def jet2(h G s:ℝ):ℝ:=6*coefficient h G*s
def third(h G:ℝ):ℝ:=6*coefficient h G

theorem actual_cubic_action {h G:ℝ}(hh:0<h)(s:ℝ):
    action3 h G s=coefficient h G*s^3:=by
  unfold action3
  have F:∀x, sqrt (euclideanMetric h (radius h x)).det*(-radiusD h x)*(s*unitField h x)^3=
      s^3*rawContact h x:=by intro x;unfold rawContact;ring
  simp_rw [F]
  rw [intervalIntegral.integral_const_mul,actual_contact_integral hh]
  unfold coefficient
  ring
theorem actual_source_jets {h G:ℝ}(hh:0<h)(s:ℝ):
    HasDerivAt (action3 h G) (jet1 h G s) s ∧
    HasDerivAt (jet1 h G) (jet2 h G s) s ∧
    HasDerivAt (jet2 h G) (third h G) s:=by
  have E:action3 h G=fun s=>coefficient h G*s^3:=funext (actual_cubic_action hh)
  refine ⟨?_,?_,?_⟩
  · rw [E]
    apply ((hasDerivAt_pow 3 s).const_mul (coefficient h G)).congr_deriv
    norm_num [jet1] <;>ring
  · have J:=(hasDerivAt_pow 2 s).const_mul (3*coefficient h G)
    change HasDerivAt (jet1 h G) _ s at J
    apply J.congr_deriv
    norm_num [jet2] <;>ring
  · have J:=(hasDerivAt_id' s).const_mul (6*coefficient h G)
    change HasDerivAt (jet2 h G) _ s at J
    simpa [third] using J

theorem actual_thermal_third {h G:ℝ}(hh:0<h)(hG:0<G):
    third h G= -contactNumber*π^2/(256*sqrt 15*G*h^2) ∧ third h G<0:=by
  have E:third h G= -contactNumber*π^2/(256*sqrt 15*G*h^2):=by
    unfold third coefficient vertex
    rw [actual_cubic_vertex.2.2.2]
    field_simp [hh.ne',hG.ne',pi_ne_zero,(sqrt_pos.mpr (by norm_num:0<(15:ℝ))).ne'] <;>ring
  refine ⟨E,?_⟩
  rw [E]
  have H:=actual_contact_number_positive
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr H) (sq_pos_of_pos pi_pos)) (by positivity)
/-- Independent D3 flux/EH normalization π/(8G5)=N²/4 and actual
Hawking scale h=πT are the same prior dictionary, here explicit
premises. Selected classical canonical-source contact susceptibility
is a genuine finite negative coefficient in this orientation. -/
theorem physical_D3_contact {h G T:ℝ}(hh:0<h)(hG:0<G)(hT:0<T)(N:ℕ)
    (newton:π/(8*G)=(N:ℝ)^2/4)(horizon:h=π*T):
    third h G= -(N:ℝ)^2*contactNumber/(128*π*sqrt 15*T^2):=by
  rw [(actual_thermal_third hh hG).1,horizon]
  have P:π=(2*G)*(N:ℝ)^2:=by
    field_simp [hG.ne'] at newton
    nlinarith
  have invG:1/G=2*(N:ℝ)^2/π:=by
    field_simp [hG.ne',pi_ne_zero]
    nlinarith
  calc
    _= -contactNumber*(1/G)/(256*sqrt 15*T^2):=by
      field_simp [pi_ne_zero,hG.ne',hT.ne',(sqrt_pos.mpr (by norm_num:0<(15:ℝ))).ne'] <;>ring
    _=_:=by rw [invG];field_simp [pi_ne_zero,hT.ne',(sqrt_pos.mpr (by norm_num:0<(15:ℝ))).ne'] <;>ring
#print axioms actual_cubic_action
#print axioms actual_source_jets
#print axioms actual_thermal_third
#print axioms physical_D3_contact
end AdS5CFT4.Gauge.ThermalCubic
