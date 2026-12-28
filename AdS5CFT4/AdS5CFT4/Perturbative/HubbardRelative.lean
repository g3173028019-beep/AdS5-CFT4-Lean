import AdS5CFT4.Perturbative.HubbardDualPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Exact local coordinate reduction of the measured
one-hole/one-down-particle hopping action. On the infinite
line a common twist is a gauge transformation, not a periodic
identity for nonzero flux. The Bloch sector is taken before
normalization: only the relative envelope is square summable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Real

def phase (p:ℝ):ℂ:=Complex.exp ((p:ℂ)*Complex.I)
theorem phase_add (p q:ℝ):phase (p+q)=phase p*phase q:=by simp [phase,add_mul,Complex.exp_add]
theorem phase_nonzero(p:ℝ):phase p≠0:=Complex.exp_ne_zero _
theorem phase_difference (p:ℝ):phase p-phase (-p)=2*Complex.I*(Real.sin p:ℂ):=by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring

def angle(p:ℝ)(x y:ℤ):ℝ:=(p/2)*((x:ℝ)+(y:ℝ))+(π/2)*((x:ℝ)-(y:ℝ))
def bloch(p:ℝ)(u:ℤ→ℂ)(x y:ℤ):ℂ:=phase (angle p x y)*u (x-y)

def fullCoord(t U:ℂ)(w:ℤ→ℤ→ℂ)(x y:ℤ):ℂ:=
  t*(-w (x+1) y-w (x-1) y+w x (y+1)+w x (y-1))-
    U*(if x=y then 0 else w x y)
def relCoord(b U:ℂ)(u:ℤ→ℂ)(r:ℤ):ℂ:=
  b*(u (r+1)+u (r-1))-U*(if r=0 then 0 else u r)
def hopping(p t:ℝ):ℝ:=2*t*Real.sin (p/2)

theorem angle_x_plus(p:ℝ)(x y:ℤ):angle p (x+1) y=angle p x y+(p/2+π/2):=by
  unfold angle;push_cast;ring
theorem angle_x_minus(p:ℝ)(x y:ℤ):angle p (x-1) y=angle p x y+(-(p/2+π/2)):=by
  unfold angle;push_cast;ring
theorem angle_y_plus(p:ℝ)(x y:ℤ):angle p x (y+1)=angle p x y+(p/2-π/2):=by
  unfold angle;push_cast;ring
theorem angle_y_minus(p:ℝ)(x y:ℤ):angle p x (y-1)=angle p x y+(-(p/2-π/2)):=by
  unfold angle;push_cast;ring

theorem shift_phase (p:ℝ):
    -phase (p/2+π/2)+phase (-(p/2-π/2))=2*(sin (p/2):ℂ) ∧
      -phase (-(p/2+π/2))+phase (p/2-π/2)=2*(sin (p/2):ℂ):=by
  have P:phase (π/2)=Complex.I:=by
    unfold phase;rw [Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp
  have N:phase (-(π/2))= -Complex.I:=by
    unfold phase;rw [Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp
  rw [show -(p/2-π/2)=-(p/2)+π/2 by ring,show -(p/2+π/2)=-(p/2)+(-(π/2)) by ring,
    show p/2-π/2=p/2+(-(π/2)) by ring]
  simp only [phase_add,P,N]
  have E:(-Complex.I)*(phase (p/2)-phase (-(p/2)))=2*(sin (p/2):ℂ):=by
    rw [phase_difference,show -Complex.I*(2*Complex.I*(sin (p/2):ℂ))=2*(sin (p/2):ℂ) by
      calc _=(-2*Complex.I^2)*(sin (p/2):ℂ):=by ring
           _=_:=by rw [Complex.I_sq];ring]
  constructor <;>linear_combination E

theorem original_relative(p t U:ℝ)(u:ℤ→ℂ)(x y:ℤ):
    fullCoord (t:ℂ) (U:ℂ) (bloch p u) x y=
      phase (angle p x y)*relCoord (hopping p t:ℂ) (U:ℂ) u (x-y):=by
  unfold fullCoord relCoord bloch hopping
  simp only [angle_x_plus,angle_x_minus,angle_y_plus,angle_y_minus,phase_add,
    show x+1-y=x-y+1 by omega,show x-1-y=x-y-1 by omega,
    show x-(y+1)=x-y-1 by omega,show x-(y-1)=x-y+1 by omega]
  have P:=shift_phase p
  push_cast at P ⊢
  simp only [phase_add] at P
  have C:(if x=y then 0 else phase (angle p x y)*u (x-y)) =
      phase (angle p x y)*(if x-y=0 then 0 else u (x-y)):=by
    by_cases H:x=y
    · rw [if_pos H,if_pos (by omega),mul_zero]
    · rw [if_neg H,if_neg (by omega)]
  rw [C]
  linear_combination
    (↑t*phase (angle p x y)*u (x-y+1))*P.1+
    (↑t*phase (angle p x y)*u (x-y-1))*P.2

theorem bloch_translation(p:ℝ)(u:ℤ→ℂ)(x y:ℤ):
    bloch p u (x+1) (y+1)=phase p*bloch p u x y:=by
  unfold bloch
  rw [show angle p (x+1) (y+1)=angle p x y+p by unfold angle;push_cast;ring,
    show x+1-(y+1)=x-y by omega,phase_add]
  ring

#print axioms original_relative
#print axioms bloch_translation
end AdS5CFT4.Perturbative.Hubbard
