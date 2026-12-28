import AdS5CFT4.Moduli.HMSheet
/-! All orbit Euler equations, including at the turning point. Both
radial force and canonical momenta are derivatives of the same measured
generalized area, not independent radial constraints. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Filter Set
open scoped Topology
def radialForce(x V R:ℝ):ℝ:=deriv (fun z=>action (z^2) (unscaledF z) V R) x
theorem lapse_d {x:ℝ}(hx:0<x):HasDerivAt unscaledF (2*x+2/x^3) x:=by
  have d:=(hasDerivAt_id x).pow 2
  apply (d.sub ((hasDerivAt_const x 1).fun_div d (pow_ne_zero 2 hx.ne'))).congr_deriv
  dsimp;field_simp [hx.ne'] <;>ring
theorem force_d {x V R:ℝ}(hx:0<x)(q:0<normF (unscaledF x) V R):
    radialForce x V R=2*x*sqrt (normF (unscaledF x) V R)-
      x^2*(2*x+2/x^3)*V^2/(2*sqrt (normF (unscaledF x) V R)):=by
  have a:=((lapse_d hx).neg.mul_const (V^2)).add_const (2*V*R)
  have D:=((hasDerivAt_id x).pow 2).mul (a.sqrt q.ne')
  unfold radialForce;apply HasDerivAt.deriv;apply D.congr_deriv;dsimp [normF];ring
def normalMomentum(a y:ℝ):ℝ:=pRadius ((depth a y)^2) (unscaledF (depth a y)) (clockElement a y) (2*y)
def clockMomentum(a y:ℝ):ℝ:=pClock ((depth a y)^2) (unscaledF (depth a y)) (clockElement a y) (2*y)
theorem both_euler {a y:ℝ}(h:a∈Ioo critical 1)(hc:chart a y):
    HasDerivAt (clockMomentum a) 0 y ∧ HasDerivAt (normalMomentum a)
      (radialForce (depth a y) (clockElement a y) (2*y)) y:=by
  let x:=depth a y; let d:=tipD a y;let s:=S a y;let e:=eng a;let A:=areaElement a y
  have xp:0<x:=depth_pos h.1 y;have dp:0<d:=tipD_pos h.1 y;have den:0<s+e:=hc
  have hA:0<A:=area_pos h.1 y
  have ct:ContinuousAt (fun t=>S a t+eng a) y:=((signed_diff h y).continuousAt.add continuousAt_const)
  have ev:∀ᶠ t in 𝓝 y,chart a t:=ct (lt_mem_nhds hc)
  constructor
  · apply (hasDerivAt_const y (eng a)).congr_of_eventuallyEq
    filter_upwards [ev] with t ht;exact (curve_regular h ht).2.1
  have D:=((actual_radius_deriv a y).pow 4).div ((signed_deriv h y).add_const _) hc.ne'
  apply (D.congr_of_eventuallyEq (ev.mono fun t ht=> (curve_regular h ht).2.2)).congr_deriv
  have M: action (x^2) (unscaledF x) (A/(s+e)) (2*y)=A:=(curve_regular h hc).1
  have root:sqrt (normF (unscaledF x) (A/(s+e)) (2*y))=A/x^2:=by
    apply (eq_div_iff (pow_ne_zero _ xp.ne')).mpr;unfold action at M;simpa [mul_comm] using M
  have q:0<normF (unscaledF x) (A/(s+e)) (2*y):=sqrt_pos.mp (root ▸ div_pos hA (sq_pos_of_pos xp))
  change (↑4*x^(4-1)*(2*y)*(s+e)-x^4*((6*x^5-2*x)/d))/(s+e)^2=radialForce x (A/(s+e)) (2*y)
  rw [force_d xp q,root]
  change _=2*x*((2*x^4/d)/x^2)-x^2*(2*x+2/x^3)*((2*x^4/d)/(s+e))^2/(2*((2*x^4/d)/x^2))
  have Sx:s^2=e^2+x^6-x^2:=signed_identity h y
  have sy:y*d=s:=rfl
  field_simp [xp.ne',dp.ne',den.ne'];ring_nf at *
  first | linear_combination (norm:=ring_nf) 4*x^3*Sx+8*x^3*(s+e)*sy | rw [←sy] at *;nlinarith only [Sx] | simp [s,S] at *
#print axioms force_d
#print axioms both_euler
end AdS5CFT4.Moduli.HM
