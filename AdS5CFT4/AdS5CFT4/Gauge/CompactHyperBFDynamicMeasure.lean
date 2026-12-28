import AdS5CFT4.Gauge.CompactHyperBFDynamicField
/-! Actual compact radial change of variable for both terms of the
renormalized spatial-energy square and the Lorentzian time norm.
All endpoint integrability and signs are treated in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (f mass)
def grad(h s t:ℝ):ℝ:=2*s^2/h^2*(1-t)*(A h+B h*t)*t^(2*s-1)
def potential(h s t:ℝ):ℝ:=2*mass h/h^4*(1-t)*t^(2*s)
def timeNorm(h s t:ℝ):ℝ:=t^(2*s-1)/(2*(A h+B h*t))
def radialTime(h s r:ℝ):ℝ:=r^3/f (mass h) r*(dynamicField h s r)^2

theorem actual_coefficients {h t:ℝ}(hh:0<h)(ht:0<t)(ht1:t<1)(he:0<A h)(hc:h<1):
    let r:=radius h t
    r^3*f (mass h) r*(2*h^2/r^5)^2*radiusD h t=
       2/h^2*t*(1-t)*(A h+B h*t) ∧
    (4*mass h/r)*(1/r^2)^2*radiusD h t=2*mass h/h^4*(1-t) ∧
    r^3/f (mass h) r*(1/r^2)^2*radiusD h t=1/(2*t*(A h+B h*t)):=by
  dsimp only
  let r:=radius h t
  have rp:0<r:=radius_pos hh ht1
  have R:r^2=h^2/(1-t):=radius_sq ht1
  have F:f (mass h) r=t*(A h+B h*t)/(1-t):=actual_composed_lapse hh ht1
  have P:0<A h+B h*t:=by
    have hb:0<B h:=by unfold B;nlinarith [pow_lt_pow_left₀ hc hh.le (by decide:2≠0)]
    positivity
  change r^3*f (mass h) r*(2*h^2/r^5)^2*(r/(2*(1-t)))=
       2/h^2*t*(1-t)*(A h+B h*t) ∧
    (4*mass h/r)*(1/r^2)^2*(r/(2*(1-t)))=2*mass h/h^4*(1-t) ∧
    r^3/f (mass h) r*(1/r^2)^2*(r/(2*(1-t)))=1/(2*t*(A h+B h*t))
  rw [F]
  constructor
  · have E:r^3*(2*h^2/r^5)^2*r=4*h^4/(r^2)^3:=by field_simp [rp.ne'] <;>ring
    rw [show r^3*(t*(A h+B h*t)/(1-t))*(2*h^2/r^5)^2*(r/(2*(1-t)))=
      (r^3*(2*h^2/r^5)^2*r)*(t*(A h+B h*t)/(1-t))/(2*(1-t)) by ring,E,R]
    field_simp [hh.ne',(sub_pos.mpr ht1).ne'] <;>ring
  constructor
  · rw [show 4*mass h/r*(1/r^2)^2*(r/(2*(1-t)))=2*mass h/((r^2)^2*(1-t)) by field_simp [rp.ne'] <;>ring,R]
    field_simp [hh.ne',(sub_pos.mpr ht1).ne'] <;>ring
  · rw [show r^3/(t*(A h+B h*t)/(1-t))*(1/r^2)^2*(r/(2*(1-t)))=
      1/(2*t*(A h+B h*t)) by field_simp [rp.ne',P.ne',ht.ne',(sub_pos.mpr ht1).ne'] <;>ring]
theorem actual_measured_square {h t:ℝ}(hh:0<h)(ht:0<t)(ht1:t<1)(he:0<A h)(hc:h<1)(s:ℝ):
    square (mass h) (dynamicField h s) (radius h t)*radiusD h t=grad h s t+potential h s t:=by
  obtain ⟨G,M,T⟩:=actual_coefficients hh ht ht1 he hc
  unfold square grad potential
  rw [actual_dynamic_completed_D hh (radius_ext hh ht ht1),
    actual_dynamic_value hh ht1,actual_t_inverse hh ht1]
  rw [show ((2*h^2/(radius h t)^5)*(s*t^(s-1)))^2=
    (2*h^2/(radius h t)^5)^2*(s^2*(t^(s-1)*t^(s-1))) by ring]
  rw [show (1/(radius h t)^2*t^s)^2=
    (1/(radius h t)^2)^2*(t^s*t^s) by ring,add_mul]
  rw [show radius h t^3*f (mass h) (radius h t)*
      ((2*h^2/(radius h t)^5)^2*(s^2*(t^(s-1)*t^(s-1))))*radiusD h t=
      (radius h t^3*f (mass h) (radius h t)*(2*h^2/(radius h t)^5)^2*radiusD h t)*
        (s^2*(t^(s-1)*t^(s-1))) by ring,
    show 4*mass h/radius h t*((1/(radius h t)^2)^2*(t^s*t^s))*radiusD h t=
     (4*mass h/radius h t*(1/(radius h t)^2)^2*radiusD h t)*(t^s*t^s) by ring,
    G,M,←rpow_add ht,←rpow_add ht]
  have E:t*t^(s-1+(s-1))=t^(2*s-1):=by
    calc t*t^(s-1+(s-1))=t^(1:ℝ)*t^(s-1+(s-1)):=by rw [rpow_one]
         _=t^(2*s-1):=by rw [←rpow_add ht];congr 1;ring
  rw [show s+s=2*s by ring]
  calc
    _= 2*s^2/h^2*(1-t)*(A h+B h*t)*(t*t^(s-1+(s-1)))+
        2*mass h/h^4*(1-t)*t^(2*s):=by ring
    _=_:=by rw [E]

theorem actual_measured_time {h t:ℝ}(hh:0<h)(ht:0<t)(ht1:t<1)(he:0<A h)(hc:h<1)(s:ℝ):
    radialTime h s (radius h t)*radiusD h t=timeNorm h s t:=by
  obtain ⟨_,_,T⟩:=actual_coefficients hh ht ht1 he hc
  unfold radialTime timeNorm
  rw [actual_dynamic_value hh ht1]
  rw [show (1/(radius h t)^2*t^s)^2=(1/(radius h t)^2)^2*(t^s*t^s) by ring,
    show radius h t^3/f (mass h) (radius h t)*((1/(radius h t)^2)^2*(t^s*t^s))*radiusD h t=
     (radius h t^3/f (mass h) (radius h t)*(1/(radius h t)^2)^2*radiusD h t)*(t^s*t^s) by ring,
    T,←rpow_add ht,show s+s=2*s by ring]
  have E:t^(2*s)/t=t^(2*s-1):=by
    calc t^(2*s)/t=t^(2*s)/t^(1:ℝ):=by rw [rpow_one]
         _=t^(2*s-1):=by rw [←rpow_sub ht]
  have P:0<A h+B h*t:=by
    have hb:0<B h:=by unfold B;nlinarith [pow_lt_pow_left₀ hc hh.le (by decide:2≠0)]
    positivity
  rw [show 1/(2*t*(A h+B h*t))*t^(2*s)= (t^(2*s)/t)/(2*(A h+B h*t)) by field_simp [ht.ne',P.ne'],E]
#print axioms actual_coefficients
#print axioms actual_measured_square
#print axioms actual_measured_time
end AdS5CFT4.Gauge.CompactHyperBF
