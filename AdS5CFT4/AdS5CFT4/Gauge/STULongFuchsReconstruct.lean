import AdS5CFT4.Gauge.STULongFuchsAnalyticMode
import AdS5CFT4.Gauge.FuchsPhaseDerivative
/-! Genuine radial reconstruction in the original static gauge.
The actual Frobenius exponent and all fifteen actual integer
weights are differentiated. The regular-singular differential
equation becomes the physical exterior Cramer/matter ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
def frobState(Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ→State15)(r:ℝ):State15:=
  fun i=>frobPhase (horNu Q h s) (r-h)*((r-h:ℝ):ℂ)^(weight i)*y (r-h) i
theorem frob_state_scale(Q:Charge){h r:ℝ}(hr:h<r)(s:ℂ)(y:ℝ→State15):
    frobState Q h s y r=frobPhase (horNu Q h s) (r-h) • horToStatic ((r-h:ℝ):ℂ) (y (r-h)):=by
  ext i
  rw [Pi.smul_apply,hor_state_read _ (ofReal_ne_zero.mpr (sub_pos.mpr hr).ne')]
  simp only [frobState,smul_eq_mul,mul_assoc]
theorem actual_frob_state_d{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {y:ℝ→State15}{dy:State15}(J:HasDerivAt y dy (r-h))
    (F:(r-h) • dy=physicalFuchs Q h s (k:ℂ) r (y (r-h))):
    HasDerivAt (frobState Q h s y) (physSlope Q h qp s (k:ℂ) (r,frobState Q h s y r)) r:=by
  let x:ℂ:=((r-h:ℝ):ℂ)
  have xp:0<r-h:=sub_pos.mpr hr
  have xn:x≠0:=ofReal_ne_zero.mpr xp.ne'
  let ν:=horNu Q h s
  apply hasDerivAt_pi.mpr
  intro i
  have D:=frob_weight_field ν (weight i) xp (hasDerivAt_pi.mp J i)
  have H:=D.comp_sub_const r h
  apply H.congr_deriv
  have E:=congrArg (fun a:State15=>a i) F
  rw [physical_fuchs_exterior hp hr qp temp hs hk] at E
  change x*dy i=x^(1-weight i)*physSlope Q h qp s (k:ℂ) (r,horToStatic x (y (r-h))) i-
    (ν+(weight i:ℂ))*y (r-h) i at E
  rw [frob_state_scale Q hr s y,←physLin_apply,map_smul,Pi.smul_apply,smul_eq_mul,physLin_apply]
  change frobPhase ν (r-h)*x^(weight i-1)*((ν+(weight i:ℂ))*y (r-h) i+x*dy i)=_
  rw [E]
  rw [add_sub_cancel]
  rw [mul_assoc (frobPhase ν (r-h)),←mul_assoc (x^(weight i-1)),←zpow_add₀ xn]
  simp [ν,x]
#print axioms actual_frob_state_d
end AdS5CFT4.Gauge.STULongDual
