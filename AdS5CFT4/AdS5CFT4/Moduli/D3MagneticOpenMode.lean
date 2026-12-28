import AdS5CFT4.Moduli.D3MagneticOpenBulk

/-! Actual real circularly polarized normal modes on the strip.
Their mixed endpoint rows are the original two-form boundary
variation, and their second time/spatial derivatives solve the
original free worldsheet wave equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Matrix

def profile(ω a b s:ℝ):ℝ:=a*cos (ω*s)+b*sin (ω*s)
def profileD(ω a b s:ℝ):ℝ:=ω*(-a*sin (ω*s)+b*cos (ω*s))

theorem profile_jet(ω a b s:ℝ):HasDerivAt (profile ω a b) (profileD ω a b s) s:=by
  have W:HasDerivAt (fun s=>ω*s) ω s:=by simpa using (hasDerivAt_id s).const_mul ω
  apply (((W.cos).const_mul a).add ((W.sin).const_mul b)).congr_deriv
  unfold profileD
  ring

theorem profileD_jet(ω a b s:ℝ):HasDerivAt (profileD ω a b) (-ω^2*profile ω a b s) s:=by
  have W:HasDerivAt (fun s=>ω*s) ω s:=by simpa using (hasDerivAt_id s).const_mul ω
  apply ((((W.sin).const_mul (-a)).add ((W.cos).const_mul b)).const_mul ω).congr_deriv
  unfold profile
  ring

def modeX(ω a b t s:ℝ):ℝ:=profile ω a b s*cos (ω*t)
def modeY(ω a b t s:ℝ):ℝ:= -profile ω a b s*sin (ω*t)
def modeXt(ω a b t s:ℝ):ℝ:= -ω*profile ω a b s*sin (ω*t)
def modeYt(ω a b t s:ℝ):ℝ:= -ω*profile ω a b s*cos (ω*t)
def modeXs(ω a b t s:ℝ):ℝ:=profileD ω a b s*cos (ω*t)
def modeYs(ω a b t s:ℝ):ℝ:= -profileD ω a b s*sin (ω*t)

theorem actual_mode_jets(ω a b t s:ℝ):
    HasDerivAt (fun t=>modeX ω a b t s) (modeXt ω a b t s) t ∧
    HasDerivAt (fun t=>modeY ω a b t s) (modeYt ω a b t s) t ∧
    HasDerivAt (modeX ω a b t) (modeXs ω a b t s) s ∧
    HasDerivAt (modeY ω a b t) (modeYs ω a b t s) s:=by
  have W:HasDerivAt (fun t=>ω*t) ω t:=by simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_,?_,?_,?_⟩
  · apply (W.cos.const_mul (profile ω a b s)).congr_deriv
    unfold modeXt
    ring
  · apply (W.sin.const_mul (-profile ω a b s)).congr_deriv
    unfold modeYt
    ring
  · exact (profile_jet ω a b s).mul_const _
  · exact ((profile_jet ω a b s).neg).mul_const _

theorem actual_worldsheet_wave(ω a b t s:ℝ):
    HasDerivAt (fun t=>modeXt ω a b t s) (-ω^2*modeX ω a b t s) t ∧
    HasDerivAt (fun t=>modeYt ω a b t s) (-ω^2*modeY ω a b t s) t ∧
    HasDerivAt (modeXs ω a b t) (-ω^2*modeX ω a b t s) s ∧
    HasDerivAt (modeYs ω a b t) (-ω^2*modeY ω a b t s) s:=by
  have W:HasDerivAt (fun t=>ω*t) ω t:=by simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_,?_,?_,?_⟩
  · apply (W.sin.const_mul (-ω*profile ω a b s)).congr_deriv
    unfold modeX
    ring
  · apply (W.cos.const_mul (-ω*profile ω a b s)).congr_deriv
    unfold modeY
    ring
  · apply ((profileD_jet ω a b s).mul_const (cos (ω*t))).congr_deriv
    unfold modeX
    ring
  · apply (((profileD_jet ω a b s).neg).mul_const (sin (ω*t))).congr_deriv
    unfold modeY
    ring

def boundaryPair(b0 ω a b s:ℝ):Prop:=
    ∀t,modeXs ω a b t s+b0*modeYt ω a b t s=0 ∧
       modeYs ω a b t s-b0*modeXt ω a b t s=0

theorem actual_mode_boundary(b0 ω a b s:ℝ):
    boundaryPair b0 ω a b s ↔ profileD ω a b s-b0*ω*profile ω a b s=0:=by
  unfold boundaryPair
  constructor
  · intro H
    have E:=(H 0).1
    simpa [modeXs,modeYt,sub_eq_add_neg,mul_assoc] using E
  · intro H t
    unfold modeXs modeYs modeXt modeYt
    constructor
    · linear_combination cos (ω*t)*H
    · linear_combination -sin (ω*t)*H

theorem original_mode_boundary {α:ℝ}(ap:0<α)(B ω a b s:ℝ):
    (∀t u v,boundaryRead (stringTension α) B
      (modeXs ω a b t s) (modeYs ω a b t s)
      (modeXt ω a b t s) (modeYt ω a b t s) u v=0) ↔
      boundaryPair (stringScale α*B) ω a b s:=by
  unfold boundaryPair
  constructor
  · intro H t;exact (actual_string_boundary ap B _ _ _ _).mp (H t)
  · intro H t;exact (actual_string_boundary ap B _ _ _ _).mpr (H t)

def leftRight(b0 b1 ω a b:ℝ):Prop:=boundaryPair b0 ω a b 0 ∧ boundaryPair b1 ω a b π

theorem first_boundary {ω:ℝ}(wn:ω≠0)(b0 a b:ℝ):
    boundaryPair b0 ω a b 0 ↔ b=b0*a:=by
  rw [actual_mode_boundary]
  unfold profile profileD
  simp only [mul_zero,sin_zero,cos_zero,zero_mul,mul_zero,neg_zero,zero_add,add_zero,mul_one]
  constructor
  · intro E
    apply mul_left_cancel₀ wn
    linear_combination E
  · intro E;rw [E];ring

#print axioms actual_mode_jets
#print axioms actual_worldsheet_wave
#print axioms original_mode_boundary
end AdS5CFT4.Moduli.OpenMagnetic
