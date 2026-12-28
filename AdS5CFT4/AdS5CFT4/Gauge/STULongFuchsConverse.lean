import AdS5CFT4.Gauge.STULongFuchsReconstruct
/-! Converse physical chain rule for the selected analytic
ingoing representation. A genuine original static solution
whose weighted amplitude is differentiable necessarily
obeys the same true Fuchs ODE; no extra germ differential
condition needs to be imposed by fiat. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
theorem actual_frob_converse{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {y:ℝ→State15}{dy:State15}(J:HasDerivAt y dy (r-h))
    (F:HasDerivAt (frobState Q h s y) (physSlope Q h qp s (k:ℂ) (r,frobState Q h s y r)) r):
    (r-h) • dy=fuchsOperator Q h s (k:ℂ) r (y (r-h)):=by
  let x:ℂ:=((r-h:ℝ):ℂ)
  have xp:0<r-h:=sub_pos.mpr hr
  have xn:x≠0:=ofReal_ne_zero.mpr xp.ne'
  let ν:=horNu Q h s
  let E:=frobPhase ν (r-h)
  have En:E≠0:=frob_phase_ne _ _
  rw [actual_fuchs_operator_ext hp hr qp temp hs hk]
  funext i
  have D:HasDerivAt (fun t=>frobState Q h s y t i)
      (E*x^(weight i-1)*((ν+(weight i:ℂ))*y (r-h) i+x*dy i)) r:=
    (frob_weight_field ν (weight i) xp (hasDerivAt_pi.mp J i)).comp_sub_const r h
  have V:=D.unique (hasDerivAt_pi.mp F i)
  rw [frob_state_scale Q hr s y,←physLin_apply,map_smul,Pi.smul_apply,smul_eq_mul,physLin_apply] at V
  rw [mul_assoc] at V
  change E*(x^(weight i-1)*((ν+(weight i:ℂ))*y (r-h) i+x*dy i))=
      E*physSlope Q h qp s (k:ℂ) (r,horToStatic x (y (r-h))) i at V
  have L:=mul_left_cancel₀ En V
  have R:x^(1-weight i)*x^(weight i-1)=1:=by rw [←zpow_add₀ xn,show 1-weight i+(weight i-1)=0 by omega,zpow_zero]
  have U:=congrArg (fun z:ℂ=>x^(1-weight i)*z) L
  rw [←mul_assoc,R,one_mul] at U
  rw [physical_fuchs_exterior hp hr qp temp hs hk]
  change x*dy i=x^(1-weight i)*physSlope Q h qp s (k:ℂ) (r,horToStatic x (y (r-h))) i-
    (ν+(weight i:ℂ))*y (r-h) i
  linear_combination U
#print axioms actual_frob_converse
end AdS5CFT4.Gauge.STULongDual
