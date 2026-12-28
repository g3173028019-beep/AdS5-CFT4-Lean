import AdS5CFT4.Gauge.VectorFullCharge
/-! Actual complex sinusoidal Fourier-Laplace projection of the
three original horizontal Komar densities. Derivatives in time,
radial and longitudinal coordinates are genuine derivatives.
The source-free Einstein vector equations become exactly the
three original radial equations used by the stability theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorFull
open Real Complex
def timeMode(q:ℂ)(t:ℝ):ℂ:=Complex.exp (q*(t:ℂ))
def cMode(k x:ℝ):ℂ:=Real.cos (k*x)
def sMode(k x:ℝ):ℂ:=Real.sin (k*x)
def Fv(q:ℂ)(k:ℝ)(V:ℝ→ℂ)(t r x:ℝ):ℂ:=timeMode q t*V r*cMode k x
def Fx(q:ℂ)(k:ℝ)(X:ℝ→ℂ)(t r x:ℝ):ℂ:=timeMode q t*X r*sMode k x
theorem timeMode_jet(q:ℂ)(t:ℝ):HasDerivAt (timeMode q) (q*timeMode q t) t:=by
  unfold timeMode
  apply (((hasDerivAt_id' t).ofReal_comp.const_mul q).cexp).congr_deriv
  simp;ring
theorem cMode_jet(k x:ℝ):HasDerivAt (cMode k) (-(k:ℂ)*sMode k x) x:=by
  unfold cMode sMode
  convert (((hasDerivAt_id' x).const_mul k).cos.ofReal_comp) using 1
  push_cast
  simp
  ring
theorem sMode_jet(k x:ℝ):HasDerivAt (sMode k) ((k:ℂ)*cMode k x) x:=by
  unfold cMode sMode
  convert (((hasDerivAt_id' x).const_mul k).sin.ofReal_comp) using 1
  push_cast
  simp
  ring
theorem actual_Fvx(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ):
    deriv (fun t=>Fx q k X t r x) t-deriv (fun x=>Fv q k V t r x) x=
      timeMode q t*efield q k V X r*sMode k x:=by
  have T:=(((timeMode_jet q t).mul_const (X r)).mul_const (sMode k x)).deriv
  have Z:=((cMode_jet k x).const_mul (timeMode q t*V r)).deriv
  unfold Fx Fv
  rw [T,Z]
  unfold efield
  ring
def radDensity(q:ℂ)(k:ℝ)(V:ℝ→ℂ)(t r x:ℝ):ℂ:=timeMode q t*charge V r*cMode k x
def longDensity(q:ℂ)(k:ℝ)(X:ℝ→ℂ)(t r x:ℝ):ℂ:=timeMode q t*((B r:ℂ)*deriv X r)*sMode k x
def radialFlow(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ):ℂ:=timeMode q t*current q k V X r*sMode k x
/-- Components ∂a J^{a v}, ∂a J^{a x}, ∂a J^{a r} of the genuine
antisymmetric horizontal current in adapted gauge. -/
def timeRow(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ):ℂ:=
    -deriv (fun r=>radDensity q k V t r x) r-deriv (fun x=>longDensity q k X t r x) x
def spaceRow(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ):ℂ:=
    deriv (fun t=>longDensity q k X t r x) t+deriv (fun r=>radialFlow q k V X t r x) r
def constraintRow(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ):ℂ:=
    deriv (fun t=>radDensity q k V t r x) t-deriv (fun x=>radialFlow q k V X t r x) x
theorem actual_row_coefficients(q:ℂ)(k:ℝ)(V X:ℝ→ℂ)(t r x:ℝ)
    (D:DifferentiableAt ℝ (charge V) r)(J:DifferentiableAt ℝ (current q k V X) r):
    timeRow q k V X t r x= -(timeMode q t*cMode k x)*(deriv (charge V) r+(k:ℂ)*(B r:ℂ)*deriv X r)∧
    spaceRow q k V X t r x=timeMode q t*sMode k x*(q*(B r:ℂ)*deriv X r+deriv (current q k V X) r)∧
    constraintRow q k V X t r x=timeMode q t*cMode k x*(q*charge V r-(k:ℂ)*current q k V X r):=by
  have R:=((D.hasDerivAt.const_mul (timeMode q t)).mul_const (cMode k x)).deriv
  have B:=((sMode_jet k x).const_mul (timeMode q t*((VectorFull.B r:ℂ)*deriv X r))).deriv
  have L:=(((timeMode_jet q t).mul_const ((VectorFull.B r:ℂ)*deriv X r)).mul_const (sMode k x)).deriv
  have F:=((J.hasDerivAt.const_mul (timeMode q t)).mul_const (sMode k x)).deriv
  have T:=(((timeMode_jet q t).mul_const (charge V r)).mul_const (cMode k x)).deriv
  have Z:=((sMode_jet k x).const_mul (timeMode q t*current q k V X r)).deriv
  unfold timeRow spaceRow constraintRow radDensity longDensity radialFlow
  rw [R,B,L,F,T,Z]
  refine ⟨by ring,by ring,by ring⟩
theorem actual_original_from_rows {q:ℂ}{k:ℝ}(kn:k≠0){V X:ℝ→ℂ}
    (D:∀r>1,DifferentiableAt ℝ V r∧DifferentiableAt ℝ X r∧
      DifferentiableAt ℝ (charge V) r∧DifferentiableAt ℝ (current q k V X) r)
    (E:∀r>1,∀t x,timeRow q k V X t r x=0∧spaceRow q k V X t r x=0∧constraintRow q k V X t r x=0):
    Original q k V X:=by
  intro r rp
  obtain ⟨v,x,c,j⟩:=D r rp
  have C:=actual_row_coefficients q k V X 0 r 0 c j
  have S:=actual_row_coefficients q k V X 0 r (π/(2*k)) c j
  have B:k*(π/(2*k))=π/2:=by field_simp [kn]
  have a:=E r rp 0 0
  have b:=E r rp 0 (π/(2*k))
  rw [C.1,C.2.2] at a
  rw [S.2.1] at b
  simp [timeMode,cMode] at a
  simp [timeMode,sMode,B] at b
  refine ⟨v.hasDerivAt,x.hasDerivAt,c.hasDerivAt.congr_deriv ?_,j.hasDerivAt.congr_deriv ?_,?_⟩
  · linear_combination -a.1
  · linear_combination b.2.1
  · linear_combination -a.2.2
#print axioms actual_Fvx
#print axioms actual_row_coefficients
#print axioms actual_original_from_rows
end AdS5CFT4.Gauge.VectorFull
