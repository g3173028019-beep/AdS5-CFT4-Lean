import AdS5CFT4.Gauge.SO5UpliftProfile
/-! The three independent exact nonlinear Einstein scalar identities
at every 0<θ<π. No integration or near-pole truncation used. Multiplying
the raised Ricci by sqrt(Δ) removes square roots; the remaining stress
is 9a⁴/Δ². In particular the radial and S4 directions separately have
the five-form's positive eigenvalue, despite genuinely nonround fibre.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set
def Q(a t:ℝ):ℝ:=9*a^4/(Delta a t)^2
theorem exact_scaled_ext {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    4*(-3*a^2/2)+3*a^2*xxTerm (AP a t) (BP a t) (CP a t) (APP a t)= -Q a t:=by
  have sn:sin t≠0:=(sine_pos ht).ne'
  have dd:Delta a t≠0:=(Delta_pos ha t).ne'
  have tr:=sin_sq_add_cos_sq t
  unfold xxTerm AP BP CP APP Q
  -- BP unfolds AP only if unfolding order revisits; explicit unfold remains
  simp only [AP]
  unfold Delta
  have d:1+2*cos t^2≠0:=by positivity
  field_simp [ha.ne',sn,d]
  ring_nf
  rw [show sin t^2=1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
theorem exact_scaled_rad {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    3*a^2*rrTerm (AP a t) (BP a t) (CP a t) (APP a t) (CPP a t)= Q a t:=by
  have sn:sin t≠0:=(sine_pos ht).ne'
  unfold rrTerm BP CP CPP APP AP Q Delta
  have d:1+2*cos t^2≠0:=by positivity
  field_simp [ha.ne',sn,d]
  ring_nf
  -- reduce all monomials using the actual unit-circle relation
  rw [show sin t^4=(sin t^2)^2 by ring,show sin t^2=1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
theorem exact_scaled_sphere {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    3*a*Delta a t/sin t^2+
      3*a^2*ssTerm (AP a t) (BP a t) (CP a t) (CPP a t)= Q a t:=by
  have sn:sin t≠0:=(sine_pos ht).ne'
  unfold ssTerm BP CP CPP APP AP Q Delta
  have d:1+2*cos t^2≠0:=by positivity
  field_simp [ha.ne',sn,d]
  ring_nf
  rw [show sin t^4=(sin t^2)^2 by ring,show sin t^2=1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
#print axioms exact_scaled_ext
#print axioms exact_scaled_rad
#print axioms exact_scaled_sphere
end AdS5CFT4.Gauge.SO5Uplift
