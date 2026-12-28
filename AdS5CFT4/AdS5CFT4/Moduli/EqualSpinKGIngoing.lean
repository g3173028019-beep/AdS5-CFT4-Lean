import AdS5CFT4.Moduli.EqualSpinKGRadial
/-! Real-frequency regular ingoing horizon branch with explicit
boundary assumptions. In the local corotating Rindler chart the
frequency is ω−wq, hence α=(ω−wq)/(2κL) in the x−u radial log phase
with time convention exp(−iωt/L). We require the reduced ingoing
amplitude to tend to A and its derivative times x−u to vanish.
No claim that global normalizable solutions satisfying these data
exist at complex ω, or that kinematic outgoing flux proves an
instability. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Complex Real Filter Set
open scoped Topology ComplexConjugate

def ingoingExponent(L u w ω q:ℝ):ℝ:=(ω-w*q)/(2*L*surfaceGravity L u w)
theorem kappa_squared_from_horizon {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    surfaceGravity L u w^2=quadratic u w u^2/(L^2*u^3*squashing u w u):=by
  rw [surface_gravity_actual lp up d,horizon_quadratic up d,horizon_squashing up d]
  have h:0<(1+u)/cap u w:=div_pos (by positivity) (cap_positive d)
  rw [div_pow,mul_pow,mul_pow,sq_sqrt h.le,sq_sqrt up.le]
  field_simp [up.ne',lp.ne',cap_nonzero d,show 1+u≠0 by positivity]
  <;>ring
/-- Leading 1/(x−u) coefficient after substituting the local log
phase into the actual separated real-frequency equation. The two
angular mass terms are regular and do not contribute to this
coefficient; the two singular pieces come from Q_H and h_H. -/
def indicialCoefficient(u w ω q α:ℝ):ℝ:=
  -(4/u)*quadratic u w u*α^2+
    squashing u w u*u^2/quadratic u w u*(ω-w*q)^2
theorem true_ingoing_indicial {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(ω q:ℝ):
    indicialCoefficient u w ω q (ingoingExponent L u w ω q)=0:=by
  have Q:0<quadratic u w u:=by rw [horizon_quadratic up d];exact div_pos (by positivity) (cap_positive d)
  have h:=squashing_positive up d (x:=u)
  have κ:0<surfaceGravity L u w:=by
    rw [surface_gravity_actual lp up d]
    exact div_pos (mul_pos d (sqrt_pos.2 (div_pos (by positivity) (cap_positive d)))) (by positivity)
  unfold indicialCoefficient ingoingExponent
  rw [div_pow,mul_pow,mul_pow,kappa_squared_from_horizon lp up d]
  field_simp [up.ne',lp.ne',Q.ne',h.ne',κ.ne']
  <;>ring

def ingoingPhase(u α x:ℝ):ℂ:=Complex.exp (-I*(α:ℂ)*(Real.log (x-u):ℂ))
theorem phase_norm(u α x:ℝ):‖ingoingPhase u α x‖=1:=by
  unfold ingoingPhase
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem phase_unit(u α x:ℝ):star (ingoingPhase u α x)*ingoingPhase u α x=1:=by
  change (conj (ingoingPhase u α x))*ingoingPhase u α x=1
  rw [mul_comm,Complex.mul_conj',phase_norm]
  norm_num

theorem phase_derivative {u x:ℝ}(hx:u<x)(α:ℝ):
    HasDerivAt (ingoingPhase u α) (-I*(α:ℂ)/(x-u)*ingoingPhase u α x) x:=by
  have hx':0<x-u:=sub_pos.mpr hx
  have dl:HasDerivAt (fun y:ℝ=>(Real.log (y-u):ℂ)) ((1/(x-u):ℝ):ℂ) x:=by
    simpa using (((hasDerivAt_id x).sub_const u).log hx'.ne').ofReal_comp
  have D:HasDerivAt (fun y:ℝ=>Complex.exp (-I*(α:ℂ)*(Real.log (y-u):ℂ)))
      (Complex.exp (-I*(α:ℂ)*(Real.log (x-u):ℂ))*(-I*(α:ℂ)*((1/(x-u):ℝ):ℂ))) x:=
    (dl.const_mul (-I*(α:ℂ))).cexp
  apply D.congr_deriv
  unfold ingoingPhase
  push_cast
  ring

def ingoingField(u α:ℝ)(U:ℝ→ℂ)(x:ℝ):ℂ:=ingoingPhase u α x*U x
theorem actual_ingoing_current {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hx:u<x)(α:ℝ)
    (U:ℝ→ℂ)(U':ℂ)(hU:HasDerivAt U U' x):
    radialCurrent u w (ingoingField u α U) x=
      quadratic u w x*(star (U x)*(-I*(α:ℂ)*U x+(x-u:ℝ)*U')).im:=by
  have xp:=lt_trans up hx
  have hd:HasDerivAt (ingoingField u α U)
      (-I*(α:ℂ)/(x-u)*ingoingPhase u α x*U x+ingoingPhase u α x*U') x:=
    (phase_derivative hx α).fun_mul hU
  have f:x^2*lapse u w x=(x-u)*quadratic u w x:=by
    rw [lapse_factor up d xp.ne']
    field_simp [xp.ne']
  unfold radialCurrent weightedFlux
  rw [hd.deriv,f]
  unfold ingoingField
  have E:(star (ingoingPhase u α x*U x))*
      ((((x-u)*quadratic u w x:ℝ):ℂ)*
      (-I*(α:ℂ)/(x-u)*ingoingPhase u α x*U x+ingoingPhase u α x*U'))=
      (star (ingoingPhase u α x)*ingoingPhase u α x)*((quadratic u w x:ℝ):ℂ)*
        (star (U x)*(-I*(α:ℂ)*U x+(x-u:ℝ)*U')):=by
    simp only [star_mul',Complex.ofReal_mul]
    push_cast
    have ne:((x:ℂ)-u)≠0:=by exact_mod_cast (sub_pos.mpr hx).ne'
    field_simp [ne]
    <;>ring
  rw [E]
  rw [phase_unit,one_mul]
  simp [Complex.mul_im]

structure IngoingData(u:ℝ) where
  reduced:ℝ→ℂ
  amplitude:ℂ
  diff:∀x>u,DifferentiableAt ℝ reduced x
  ampLimit:Tendsto reduced (𝓝[>]u) (𝓝 amplitude)
  smallDerivative:Tendsto (fun x=>((x-u:ℝ):ℂ)*deriv reduced x) (𝓝[>]u) (𝓝 0)

theorem actual_horizon_current_limit {u w:ℝ}(up:0<u)(d:0<nonext u w)(α:ℝ)(A:IngoingData u):
    Tendsto (radialCurrent u w (ingoingField u α A.reduced)) (𝓝[>]u)
      (𝓝 (-(quadratic u w u)*α*Complex.normSq A.amplitude)):=by
  have c:Continuous (quadratic u w):=by unfold quadratic;fun_prop
  have hq:Tendsto (quadratic u w) (𝓝[>]u) (𝓝 (quadratic u w u)):=(c.tendsto u).mono_left nhdsWithin_le_nhds
  have conjugate:Tendsto (fun x=>star (A.reduced x)) (𝓝[>]u) (𝓝 (star A.amplitude)):=
    (continuous_star.tendsto _).comp A.ampLimit
  have sol:=conjugate.mul ((A.ampLimit.const_mul (-I*(α:ℂ))).add A.smallDerivative)
  have im:= (Complex.continuous_im.tendsto _).comp sol
  have full:=hq.mul im
  have e:quadratic u w u*(star A.amplitude*(-I*(α:ℂ)*A.amplitude+0)).im=
      -(quadratic u w u)*α*Complex.normSq A.amplitude:=by
    simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [e] at full
  apply full.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (actual_ingoing_current up d hx α A.reduced _ (A.diff x hx).hasDerivAt).symm

theorem exact_ingoing_flux {L u w ω q m:ℝ}{l:ℕ}(up:0<u)(d:0<nonext u w)
    (R:ExteriorMode u w ω q m l)(A:IngoingData u)
    (incoming:R.field=ingoingField u (ingoingExponent L u w ω q) A.reduced){x:ℝ}(hx:u<x):
    radialCurrent u w R.field x= -(quadratic u w u)*ingoingExponent L u w ω q*Complex.normSq A.amplitude:=by
  have e:=actual_horizon_current_limit up d (ingoingExponent L u w ω q) A
  rw [←incoming] at e
  have const:Tendsto (radialCurrent u w R.field) (𝓝[>]u) (𝓝 (radialCurrent u w R.field x)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact conserved_current up R hx hy
  exact tendsto_nhds_unique const e

theorem actual_superradiant_flux_sign {L u w ω q m:ℝ}{l:ℕ}(lp:0<L)(up:0<u)(d:0<nonext u w)
    (R:ExteriorMode u w ω q m l)(A:IngoingData u)(ane:A.amplitude≠0)
    (incoming:R.field=ingoingField u (ingoingExponent L u w ω q) A.reduced){x:ℝ}(hx:u<x):
    (0<radialCurrent u w R.field x ↔ ω<w*q):=by
  rw [exact_ingoing_flux up d R A incoming hx]
  have Q:0<quadratic u w u:=by rw [horizon_quadratic up d];exact div_pos (by positivity) (cap_positive d)
  have k:0<surfaceGravity L u w:=by
    rw [surface_gravity_actual lp up d]
    exact div_pos (mul_pos d (sqrt_pos.2 (div_pos (by positivity) (cap_positive d)))) (by positivity)
  have n:0<Complex.normSq A.amplitude:=Complex.normSq_pos.2 ane
  have e:-(quadratic u w u)*ingoingExponent L u w ω q*Complex.normSq A.amplitude=
      (quadratic u w u*Complex.normSq A.amplitude/(2*L*surfaceGravity L u w))*(w*q-ω):=by
    unfold ingoingExponent;ring
  rw [e,mul_pos_iff]
  have p:0<quadratic u w u*Complex.normSq A.amplitude/(2*L*surfaceGravity L u w):=by positivity
  simp [p,not_lt_of_ge p.le,sub_pos]

#print axioms phase_derivative
#print axioms actual_ingoing_current
#print axioms actual_horizon_current_limit
#print axioms exact_ingoing_flux
#print axioms actual_superradiant_flux_sign
end AdS5CFT4.Moduli.EqualSpin
