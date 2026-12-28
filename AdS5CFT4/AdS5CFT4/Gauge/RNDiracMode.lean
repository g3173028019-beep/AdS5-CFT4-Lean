import AdS5CFT4.Gauge.RNDiracOperator
import AdS5CFT4.Gauge.RNDiracHelicity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! Genuine real-coordinate derivatives of complex positive-log radial
powers and plane phases. No formal derivative placeholders: the
raw 5d operator is applied to actual fields on z>0. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix AdS5CFT4.SUSY.SchurKK
def radialPower(d:ℂ)(z:ℝ):ℂ:=Complex.exp (d*(Real.log z:ℂ))
def phase(c:ℂ)(x:ℝ):ℂ:=Complex.exp (c*(x:ℂ))
theorem power_jet(d:ℂ){z:ℝ}(zp:0<z):HasDerivAt (radialPower d) (d/(z:ℂ)*radialPower d z) z:=by
  unfold radialPower
  apply ((((Real.hasDerivAt_log zp.ne').ofReal_comp).const_mul d).cexp).congr_deriv
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem phase_jet(c:ℂ)(x:ℝ):HasDerivAt (phase c) (c*phase c x) x:=by
  unfold phase
  apply (((hasDerivAt_id' x).ofReal_comp).const_mul c).cexp.congr_deriv
  norm_num <;>ring
def amplitude(d:ℂ)(ω k:ℝ)(Y:Ix→ℝ):ℂ:=
  radialPower d (Y 0)*phase (-I*(ω:ℂ)) (Y 4)*phase (I*(k:ℂ)) (Y 3)
def spinField(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ):V4:=amplitude d ω k Y • v
def coord(Y:Ix→ℝ)(i:Ix)(x:ℝ)(j:Ix):ℝ:=if j=i then x else Y j
def gradCoeff(d:ℂ)(z ω k:ℝ)(i:Ix):ℂ:=
  if i=0 then d/(z:ℂ) else modeCoeff ω k i
def realGradient(d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ)(i:Ix):V4:=
  fun a=>deriv (fun x=>spinField d ω k v (coord Y i x) a) (Y i)
theorem true_mode_gradient (d:ℂ)(ω k:ℝ)(v:V4)(Y:Ix→ℝ)(zp:0<Y 0)(i:Ix):
    realGradient d ω k v Y i=gradCoeff d (Y 0) ω k i • spinField d ω k v Y:=by
  ext a
  unfold realGradient
  fin_cases i
  · change deriv (fun x=>spinField d ω k v (coord Y 0 x) a) (Y 0)=(gradCoeff d (Y 0) ω k 0 • spinField d ω k v Y) a
    have E:(fun x=>spinField d ω k v (coord Y 0 x) a)=
       (fun x=>radialPower d x*phase (-I*(ω:ℂ)) (Y 4)*phase (I*(k:ℂ)) (Y 3)*v a):=by
        funext x;simp [spinField,amplitude,coord]
    rw [E,((((power_jet d zp).mul_const _).mul_const _).mul_const _).deriv]
    simp [gradCoeff,spinField,amplitude];ring
  · change deriv (fun x=>spinField d ω k v (coord Y 1 x) a) (Y 1)=(gradCoeff d (Y 0) ω k 1 • spinField d ω k v Y) a
    have E:(fun x=>spinField d ω k v (coord Y 1 x) a)=(fun _=>spinField d ω k v Y a):=by
        funext x;simp [spinField,amplitude,coord]
    rw [E,deriv_const];simp [gradCoeff,modeCoeff]
  · change deriv (fun x=>spinField d ω k v (coord Y 2 x) a) (Y 2)=(gradCoeff d (Y 0) ω k 2 • spinField d ω k v Y) a
    have E:(fun x=>spinField d ω k v (coord Y 2 x) a)=(fun _=>spinField d ω k v Y a):=by
        funext x;simp [spinField,amplitude,coord]
    rw [E,deriv_const];simp [gradCoeff,modeCoeff]
  · change deriv (fun x=>spinField d ω k v (coord Y 3 x) a) (Y 3)=(gradCoeff d (Y 0) ω k 3 • spinField d ω k v Y) a
    have E:(fun x=>spinField d ω k v (coord Y 3 x) a)=
       (fun x=>radialPower d (Y 0)*phase (-I*(ω:ℂ)) (Y 4)*phase (I*(k:ℂ)) x*v a):=by
        funext x;simp [spinField,amplitude,coord]
    rw [E,(((phase_jet (I*(k:ℂ)) (Y 3)).const_mul _).mul_const _).deriv]
    simp [gradCoeff,modeCoeff,spinField,amplitude];ring
  · change deriv (fun x=>spinField d ω k v (coord Y 4 x) a) (Y 4)=(gradCoeff d (Y 0) ω k 4 • spinField d ω k v Y) a
    have E:(fun x=>spinField d ω k v (coord Y 4 x) a)=
       (fun x=>radialPower d (Y 0)*phase (-I*(ω:ℂ)) x*phase (I*(k:ℂ)) (Y 3)*v a):=by
        funext x;simp [spinField,amplitude,coord]
    rw [E,((((phase_jet (-I*(ω:ℂ)) (Y 4)).const_mul _).mul_const _).mul_const _).deriv]
    simp [gradCoeff,modeCoeff,spinField,amplitude];ring
theorem mode_nonzero(d:ℂ)(ω k:ℝ)(v:V4)(N:v≠0)(Y:Ix→ℝ):spinField d ω k v Y≠0:=by
  unfold spinField amplitude radialPower phase
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) N
#print axioms true_mode_gradient
#print axioms mode_nonzero
end AdS5CFT4.Gauge.RNDirac
