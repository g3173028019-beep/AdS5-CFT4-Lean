import AdS5CFT4.Localization.CuspLadderEnergyRemainder
/-! The published finite-effective-coupling φ² coefficient (1203.1019
Eq.50) is extracted from the independently proved true variational
remainder, not an assumed eigenvector Taylor series. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def exponent(κ φ:ℝ):ℝ:=2*sqrt (-groundEnergy κ φ)
def sourceSlope(κ:ℝ):ℝ:=κ/16*(1+sqrt (1+κ))/(1+κ+2*sqrt (1+κ))
def slopeA(κ:ℝ):ℝ:=8*κ*groundMean (nu κ) pSquared

lemma actual_slope_coefficient(κ:ℝ)(K:0 < κ):
    slopeA κ/nu κ=sourceSlope κ:=by
  have V:=nu_pos κ K
  have E:groundMean (nu κ) pSquared=meanP0Sq (nu κ):=rfl
  unfold slopeA
  rw [E,actual_p0_sq _ V]
  let v:=nu κ
  have H:sqrt (1+κ)=2*v+1:=by dsimp [v,nu];ring
  have J:v*(v+1)=κ/4:=nu_equation κ K.le
  unfold sourceSlope
  rw [H]
  change (8*κ*(v*(v+1)/(64*(2*v+1)*(2*v+3))))/v=κ/16*(1+(2*v+1))/(1+κ+2*(2*v+1))
  have N:0 < 2*v+1:=by positivity
  have Q:0 < 2*v+3:=by positivity
  have T:0 < 1+κ+2*(2*v+1):=by positivity
  have H0:1+κ+2*(2*v+1)=(2*v+1)*(2*v+3):=by nlinarith only [J]
  rw [H0]
  have VV:v≠0:=V.ne'
  field_simp [VV,N.ne',Q.ne']
  <;>ring

lemma exponent_sq(κ φ:ℝ)(K:0 < κ)(P:-1 < cos φ):
    exponent κ φ^2= -4*groundEnergy κ φ:=by
  unfold exponent
  rw [mul_pow,sq_sqrt (neg_nonneg.mpr (actual_ground_negative K P).le)]
  ring

lemma exponent_zero(κ:ℝ)(K:0 < κ):exponent κ 0=nu κ:=by
  have P:-1 < cos (0:ℝ):=by simp
  have H:=exponent_sq κ 0 K P
  rw [actual_zero_energy κ K] at H
  have N:0 ≤ exponent κ 0:=by unfold exponent;positivity
  have V:=nu_pos κ K
  apply (sq_eq_sq₀ N V.le).1
  linarith only [H]

def exponentR(κ:ℝ):ℝ:=
    2*expansionR κ/nu κ+2*slopeA κ*(slopeA κ+expansionR κ)/(nu κ)^3

theorem actual_exponent_expansion(κ φ:ℝ)(K:0 < κ)(P:0 ≤ cos φ)
    (D:0 < dAngle φ)(S:16*κ*dAngle φ*M0*gapC (nu κ) ≤ 1):
    |exponent κ φ-nu κ-2*sourceSlope κ*dAngle φ| ≤ exponentR κ*(dAngle φ)^2:=by
  let v:=nu κ
  let A:=slopeA κ
  let R:=expansionR κ
  let d:=dAngle φ
  let y:=exponent κ φ-v
  let e:=groundEnergy κ 0-A*d-groundEnergy κ φ
  have V:0 < v:=nu_pos κ K
  have Q:-1 < cos φ:=by linarith
  have R0:0 ≤ R:=by
    unfold R expansionR
    exact add_nonneg (mul_nonneg (by positivity) (gapC_pos _ V).le) (by positivity)
  have A0:0 ≤ A:=by
    unfold A slopeA
    have T:0 ≤ groundMean (nu κ) pSquared:=(groundMean_range _ V _ M0 pSquared_measurable pSquared_bound).1
    positivity
  have E:0 ≤ e ∧ e ≤ R*d^2:=by
    have H:=actual_energy_remainder κ φ K P D S
    dsimp only [e,R,d,A,slopeA]
    convert H using 2 <;> ring
  have H0:0 ≤ y:=sub_nonneg.mpr (actual_finite_exponent_bound K Q).1
  have H1: y*(2*v+y)=4*(A*d+e):=by
    have H:=exponent_sq κ φ K Q
    have J:=actual_zero_energy κ K
    dsimp only [y,e,v]
    rw [J]
    linarith only [H]
  have D1:d ≤ 1:=by dsimp [d,dAngle];linarith
  have B1:d^2 ≤ d:=by nlinarith [mul_nonneg D.le (sub_nonneg.mpr D1)]
  have B2:e ≤ R*d:=E.2.trans (mul_le_mul_of_nonneg_left B1 R0)
  have H2:y*(2*v) ≤ 4*(A+R)*d:=by nlinarith [sq_nonneg y,E.1,E.2,B2,H1]
  have Y:y ≤ (2*(A+R)/v)*d:=by
    have L:y*v ≤ 2*(A+R)*d:=by linarith only [H2]
    have J:= (le_div_iff₀ V).2 L
    convert J using 1 <;>ring
  have T:(y-2*A*d/v)*(2*v+y)=4*e-2*A*d*y/v:=by
    field_simp [V.ne']
    linear_combination v*H1 
  have Y0:0 ≤ 2*A*d*y/v:=by positivity
  have Eupper:(y-2*A*d/v)*(2*v+y)≤4*R*d^2:=by linarith only [T,Y0,E.2]
  have P0:0 < 2*v+y:=by positivity
  have W: y-2*A*d/v ≤ 2*R*d^2/v:=by
    have X:0 ≤ 2*R*d^2/v:=by positivity
    have L:=mul_nonneg X H0
    have H:(2*R*d^2/v)*(2*v+y)=4*R*d^2+(2*R*d^2/v)*y:=by field_simp [V.ne'];ring
    have J: (y-2*A*d/v)*(2*v+y) ≤ (2*R*d^2/v)*(2*v+y):=by rw [H];linarith only [Eupper,L]
    have U: y-2*A*d/v≤2*R*d^2/v:= le_of_mul_le_mul_right J P0
    exact U
  -- For the opposite sign use the genuine y bound in the same identity.
  have U1:=mul_le_mul_of_nonneg_left Y (show 0 ≤ 2*A*d/v by positivity)
  have U2:2*A*d*y/v≤4*A*(A+R)*d^2/v^2:=by
    have L:(2*A*d/v)*y ≤ (2*A*d/v)*((2*(A+R)/v)*d):=U1
    convert L using 1 <;> field_simp [V.ne'] <;>ring
  have W0:2*A*d/v-y ≤ 2*A*(A+R)*d^2/v^3:=by
    have B: (2*A*d/v-y)*(2*v+y)≤4*A*(A+R)*d^2/v^2:=by linarith only [T,U2,E.1]
    have M:0 ≤ 2*A*(A+R)*d^2/v^3:=by positivity
    have H:(2*A*(A+R)*d^2/v^3)*(2*v+y)=4*A*(A+R)*d^2/v^2+(2*A*(A+R)*d^2/v^3)*y:=by field_simp [V.ne'];ring
    have J:(2*A*d/v-y)*(2*v+y)≤(2*A*(A+R)*d^2/v^3)*(2*v+y):=by
      rw [H];linarith only [B,mul_nonneg M H0]
    exact le_of_mul_le_mul_right J P0
  have T0:0 ≤ 2*R*d^2/v:=by positivity
  have T1:0 ≤ 2*A*(A+R)*d^2/v^3:=by positivity
  have G:2*A*d/v=2*sourceSlope κ*d:=by
    have H:=actual_slope_coefficient κ K
    change A/v=sourceSlope κ at H
    calc _=2*(A/v)*d:=by ring
         _=_:=by rw [H]
  change |y-2*sourceSlope κ*d| ≤  _
  rw [←G]
  apply abs_le.mpr
  change -( (2*R/v+2*A*(A+R)/v^3)*d^2) ≤ y-2*A*d/v ∧
    y-2*A*d/v≤(2*R/v+2*A*(A+R)/v^3)*d^2
  have E0:(2*R/v+2*A*(A+R)/v^3)*d^2=2*R*d^2/v+2*A*(A+R)*d^2/v^3:=by ring
  rw [E0]
  constructor <;> linarith only [W,W0,T0,T1]

#print axioms actual_slope_coefficient
#print axioms actual_exponent_expansion
end AdS5CFT4.Localization.LadderFinite
