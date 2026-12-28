import AdS5CFT4.Gauge.FLRWConformalWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Literal separated real Fourier modes of the actual curved wave.
Taking one spatial direction is sufficient (the spatial metric is
isotropic); no claim of a complete Fourier transform expansion or
interacting SYM state is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real
open AdS5CFT4.Gauge.IIBLinear (shift)

def realMode(q:ℝ→ℝ)(k:ℝ)(x:X4):ℝ:=q (x 0)*cos (k*x 1)
def modePart(q u:ℝ→ℝ)(k:ℝ)(x:X4)(i:Ix4):ℝ:=
  if i=0 then u (x 0)*cos (k*x 1)
  else if i=1 then -k*q (x 0)*sin (k*x 1) else 0

theorem actual_mode_part {q u:ℝ→ℝ}(dq:∀t,HasDerivAt q (u t) t)
    (k:ℝ)(x:X4)(i:Ix4):
    scalarPart (realMode q k) x i=modePart q u k x i:=by
  have A:HasDerivAt q (u (x 0)) (x 0+0):=by simpa using dq (x 0)
  have T:= (A.comp_const_add (x 0) 0).mul_const (cos (k*x 1))
  have S:HasDerivAt (fun z:ℝ=>q (x 0)*cos (k*(x 1+z)))
      (-k*q (x 0)*sin (k*x 1)) 0:=by
    have E:=((((hasDerivAt_id' (0:ℝ)).const_add (x 1)).const_mul k).cos).const_mul (q (x 0))
    apply E.congr_deriv
    simp only [add_zero,mul_one]
    ring
  fin_cases i <;>simp [scalarPart,realMode,modePart,shift,T.deriv,S.deriv]

theorem actual_mode_00 {q u:ℝ→ℝ}(dq:∀t,HasDerivAt q (u t) t)
    {x:X4}{w:ℝ}(du:HasDerivAt u w (x 0))(k:ℝ):
    scalarSecond (realMode q k) x 0 0=w*cos (k*x 1):=by
  unfold scalarSecond scalarPart
  change deriv (fun t=>scalarPart (realMode q k) (shift x 0 t) 0) 0=_
  simp_rw [actual_mode_part dq]
  have A:HasDerivAt u w (x 0+0):=by simpa using du
  simpa [modePart,shift] using ((A.comp_const_add (x 0) 0).mul_const (cos (k*x 1))).deriv

theorem actual_mode_11 {q u:ℝ→ℝ}(dq:∀t,HasDerivAt q (u t) t)(k:ℝ)(x:X4):
    scalarSecond (realMode q k) x 1 1= -k^2*q (x 0)*cos (k*x 1):=by
  unfold scalarSecond
  simp_rw [actual_mode_part dq]
  unfold scalarPart modePart
  have S:HasDerivAt (fun z:ℝ=>-k*q (x 0)*sin (k*(x 1+z)))
      (-k^2*q (x 0)*cos (k*x 1)) 0:=by
    have E:=((((hasDerivAt_id' (0:ℝ)).const_add (x 1)).const_mul k).sin).const_mul (-k*q (x 0))
    apply E.congr_deriv
    simp only [add_zero,mul_one]
    ring
  simpa [shift] using S.deriv

theorem actual_mode_transverse {q u:ℝ→ℝ}(dq:∀t,HasDerivAt q (u t) t)(k:ℝ)(x:X4):
    scalarSecond (realMode q k) x 2 2=0∧scalarSecond (realMode q k) x 3 3=0:=by
  unfold scalarSecond
  simp_rw [actual_mode_part dq]
  simp [scalarPart,modePart]

def curvatureOscillator(a v w q u b k:ℝ):ℝ:=
  b+3*(v/a)*u+(k^2/a^2+w/a+(v/a)^2)*q

theorem true_separated_mode {a v q u:ℝ→ℝ}(ap:∀t,a t≠0)
    (da:∀t,HasDerivAt a (v t) t)(dq:∀t,HasDerivAt q (u t) t)
    {x:X4}{w b:ℝ}(dv:HasDerivAt v w (x 0))(du:HasDerivAt u b (x 0))(k:ℝ):
    originalConformalWave a (realMode q k) x=
      -curvatureOscillator (a (x 0)) (v (x 0)) w (q (x 0)) (u (x 0)) b k*cos (k*x 1):=by
  rw [actual_conformal_wave ap da dv,actual_mode_00 dq du,actual_mode_part dq,
    actual_mode_11 dq,(actual_mode_transverse dq k x).1,(actual_mode_transverse dq k x).2]
  simp [modePart,curvatureOscillator,realMode]
  ring

#print axioms actual_mode_part
#print axioms actual_mode_00
#print axioms actual_mode_11
#print axioms true_separated_mode
end AdS5CFT4.Gauge.FLRW
