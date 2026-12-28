import AdS5CFT4.Gauge.RindlerKGMetric
import AdS5CFT4.Gauge.RindlerLaplace
/-! Actual scalar time/horospherical modes and coordinate derivatives.
The H³ scalar momentum parameter ν has actual eigenvalue −(ν²+1),
rather than the flat spatial momentum squared. The selected modes
are extended along the noncompact transverse directions and are
generalized mode functions, not asserted L²-normalized states. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Real Set
open scoped Topology
def timeCoeff(ω:ℂ):ℂ:= -I*ω
def hypCoeff(ν:ℝ):ℂ:= -1+I*(ν:ℂ)
def timeFactor(ω:ℂ)(t:ℝ):ℂ:=Complex.exp (timeCoeff ω*(t:ℂ))
def hypFactor(ν:ℝ)(s:ℝ):ℂ:=Complex.exp (hypCoeff ν*(s:ℂ))
theorem time_jet (ω:ℂ)(t:ℝ):HasDerivAt (timeFactor ω) (timeCoeff ω*timeFactor ω t) t:=by
  have H:=mode_jet (-timeCoeff ω) t
  have E:expMode (-timeCoeff ω)=timeFactor ω:=by funext x;simp [expMode,timeFactor]
  rw [E] at H
  simpa [mul_comm] using H
theorem hyp_jet (ν s:ℝ):HasDerivAt (hypFactor ν) (hypCoeff ν*hypFactor ν s) s:=by
  have H:=mode_jet (-hypCoeff ν) s
  have E:expMode (-hypCoeff ν)=hypFactor ν:=by funext x;simp [expMode,hypFactor]
  rw [E] at H
  simpa [mul_comm] using H
theorem time_coefficient_square(ω:ℂ):(timeCoeff ω)^2= -ω^2:=by
  unfold timeCoeff;rw [mul_pow,neg_sq,Complex.I_sq];ring
theorem hyperbolic_coefficient(ν:ℝ):(hypCoeff ν)^2+2*hypCoeff ν= -((ν:ℂ)^2+1):=by
  unfold hypCoeff
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]
def field(ω:ℂ)(ν:ℝ)(R:ℝ→ℂ)(q:Idx→ℝ):ℂ:=timeFactor ω (q 0)*R (q 1)*hypFactor ν (q 2)
def coordinate(q:Idx→ℝ)(i:Idx)(x:ℝ)(j:Idx):ℝ:=if j=i then x else q j
def actualGradient(ω:ℂ)(ν:ℝ)(R:ℝ→ℂ)(q:Idx→ℝ)(i:Idx):ℂ:=
  deriv (fun x=>field ω ν R (coordinate q i x)) (q i)
def modeGradient(ω:ℂ)(ν:ℝ)(R B:ℝ→ℂ)(q:Idx→ℝ):Idx→ℂ:=
  ![timeCoeff ω*field ω ν R q,timeFactor ω (q 0)*B (q 1)*hypFactor ν (q 2),
    hypCoeff ν*field ω ν R q,0,0]
theorem actual_gradient {ω:ℂ}{ν:ℝ}{R B:ℝ→ℂ}{q:Idx→ℝ}
    (H:HasDerivAt R (B (q 1)) (q 1)):
    actualGradient ω ν R q=modeGradient ω ν R B q:=by
  ext i
  fin_cases i
  · change actualGradient ω ν R q 0=timeCoeff ω*field ω ν R q
    have G:(fun x=>field ω ν R (coordinate q 0 x))=(fun x=>timeFactor ω x*R (q 1)*hypFactor ν (q 2)):=by
      funext x;simp [field,coordinate]
    rw [actualGradient,G,(((time_jet ω (q 0)).mul_const (R (q 1))).mul_const (hypFactor ν (q 2))).deriv]
    unfold field;ring
  · change actualGradient ω ν R q 1=timeFactor ω (q 0)*B (q 1)*hypFactor ν (q 2)
    have G:(fun x=>field ω ν R (coordinate q 1 x))=(fun x=>timeFactor ω (q 0)*R x*hypFactor ν (q 2)):=by
      funext x;simp [field,coordinate]
    rw [actualGradient,G,((H.const_mul (timeFactor ω (q 0))).mul_const (hypFactor ν (q 2))).deriv]
  · change actualGradient ω ν R q 2=hypCoeff ν*field ω ν R q
    have G:(fun x=>field ω ν R (coordinate q 2 x))=(fun x=>timeFactor ω (q 0)*R (q 1)*hypFactor ν x):=by
      funext x;simp [field,coordinate]
    rw [actualGradient,G,((hyp_jet ν (q 2)).const_mul (timeFactor ω (q 0)*R (q 1))).deriv]
    unfold field;ring
  · change actualGradient ω ν R q 3=0
    unfold actualGradient
    have G:(fun x=>field ω ν R (coordinate q 3 x))=(fun _=>field ω ν R q):=by
      funext x;simp [field,coordinate]
    rw [G,deriv_const]
  · change actualGradient ω ν R q 4=0
    unfold actualGradient
    have G:(fun x=>field ω ν R (coordinate q 4 x))=(fun _=>field ω ν R q):=by
      funext x;simp [field,coordinate]
    rw [G,deriv_const]
#print axioms actual_gradient
#print axioms hyperbolic_coefficient
end AdS5CFT4.Gauge.Rindler
