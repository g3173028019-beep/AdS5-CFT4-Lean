import AdS5CFT4.Gauge.STULongFuchsEFCoeff
/-! The analytic regular horizon metric is identified with the
actual static perturbation after the true ingoing coordinate
pullback. The matter values carry exactly the same regular
phase, and no arbitrary horizon boundary condition is substituted. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
theorem frob_metric_reads(Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ→State15)(x:ℝ):
    let E:=frobPhase (horNu Q h s) x
    (frobState Q h s y (h+x)) 0=E*y x 0∧
    (frobState Q h s y (h+x)) 1=E*(x:ℂ)*y x 1∧
    (frobState Q h s y (h+x)) 2=E*(x:ℂ)*y x 2:=by
  simp only [frobState,show h+x-h=x by ring]
  norm_num [weight]
theorem frob_matter_reads(Q:Charge)(h:ℝ)(s:ℂ)(y:ℝ→State15)(x:ℝ)(i:Fin 6):
    frobState Q h s y (h+x) (valIndex i)=frobPhase (horNu Q h s) x*y x (valIndex i):=by
  simp only [frobState,show h+x-h=x by ring]
  fin_cases i <;>norm_num [valIndex,weight]
theorem actual_regular_ef_read{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)
    (y:ℝ→State15)(P:ℝ→ℝ)(q:ℝ→ℂ){x:ℝ}(xp:0<x)(U:y x 0=(x:ℂ)*q x):
    let r:=h+x
    let f:=fEF Q (horizonM Q h) 1 r
    let u:=frobState Q h s y r
    Complex.exp (-s*(physicalTortoise Q h P r:ℂ)) •
      efPert (rootP Q r) (cEF Q r) f (u 0) (u 1) (u 2)=efRegularRead Q h s y P q x:=by
  dsimp only
  let r:=h+x
  let R:=rootP Q r
  let c0:=cEF Q r
  let f:=fEF Q (horizonM Q h) 1 r
  let g:=horizonBlack Q h r
  let E:=frobPhase (horNu Q h s) x
  let Z:=Complex.exp (-s*(physicalTortoise Q h P r:ℂ))
  let V:=regularPhase s P x
  have gn:g≠0:=physical_horizon_black_nonzero hp (by dsimp [r];linarith) qp temp
  have F:f=x*g:=by
    change fEF Q (horizonM Q h) 1 (h+x)=x*horizonBlack Q h (h+x)
    rw [horizon_black_factor Q hp,show h+x-h=x by ring]
  have fn:f≠0:=by rw [F];exact mul_ne_zero xp.ne' gn
  have T:=frob_metric_reads Q h s y x
  rw [T.1,T.2.1,T.2.2]
  change Z • efPert R c0 f (E*y x 0) (E*(x:ℂ)*y x 1) (E*(x:ℂ)*y x 2)=_
  rw [←scaled_ef]
  have L:Z*E=V:=actual_ingoing_phase hp qp s P x
  rw [show Z*(E*y x 0)=V*y x 0 by rw [←mul_assoc,L]]
  have H(j:Fin 15):Z*(E*(x:ℂ)*y x j)=V*((x:ℂ)*y x j):=by rw [←mul_assoc,←mul_assoc,L,mul_assoc]
  rw [H 1,H 2]
  rw [U]
  have gn':(g:ℂ)≠0:=ofReal_ne_zero.mpr gn
  have R1:V*((x:ℂ)*q x)=(f:ℂ)*(V*q x/(g:ℂ)):=by rw [F];push_cast;field_simp [gn'] <;>ring
  have R2:V*((x:ℂ)*y x 1)=(f:ℂ)*(V*y x 1/(g:ℂ)):=by rw [F];push_cast;field_simp [gn'] <;>ring
  rw [R1,R2,regular_EF_branch R c0 f fn]
  simp only [efRegularRead,r,R,c0,f,g,V,mul_assoc]
theorem actual_regular_matter_read{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (s:ℂ)(y:ℝ→State15)(P:ℝ→ℝ)(x:ℝ)(i:Fin 6):
    Complex.exp (-s*(physicalTortoise Q h P (h+x):ℂ))*frobState Q h s y (h+x) (valIndex i)=
      regularPhase s P x*y x (valIndex i):=by
  rw [frob_matter_reads,←mul_assoc,actual_ingoing_phase hp qp]
theorem analytic_matter_read(s:ℂ){P:ℝ→ℝ}{y:ℝ→State15}
    (P0:AnalyticAt ℝ P 0)(Y:AnalyticAt ℝ y 0)(i:Fin 6):
    AnalyticAt ℝ (fun x=>regularPhase s P x*y x (valIndex i)) 0:=
  (regular_phase_analytic s P0).mul (analyticAt_pi_iff.mp Y (valIndex i))
#print axioms actual_regular_ef_read
#print axioms actual_regular_matter_read
end AdS5CFT4.Gauge.STULongDual
