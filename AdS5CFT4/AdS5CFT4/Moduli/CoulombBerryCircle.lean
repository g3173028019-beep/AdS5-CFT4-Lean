import AdS5CFT4.Moduli.CoulombBerrySpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Vary the actual real Coulomb mass direction at fixed mass
along a unit great circle. The four-dimensional positive
Weyl-pair polarization bundle has a genuine matrix-valued
Berry connection. We compute its pullback before making
any adiabatic approximation. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

def circleDir (n v:E6)(t:ℝ):E6:=cos t • n+sin t • v
def circleTangent (n v:E6)(t:ℝ):E6:=(-sin t) • n+cos t • v

theorem circle_norm {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
    ‖circleDir n v t‖=1:=by
  have H:‖circleDir n v t‖^2=1:=by
    unfold circleDir
    rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,orth,hn,hv]
    simp only [Real.norm_eq_abs,mul_one,mul_zero,add_zero,sq_abs]
    exact cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (circleDir n v t)]

theorem real_mass_smul (c:ℝ)(v:E6):massMap (c • v)=(c:ℂ) • massMap v:=by
  change massLinear (c • v)=(c:ℂ) • massLinear v
  rw [map_smul]
  rfl

theorem circle_mass (n v:E6)(t:ℝ):
    massMap (circleDir n v t)=(cos t:ℂ) • massMap n+(sin t:ℂ) • massMap v:=by
  change massLinear (_+_)=_
  rw [map_add,←show massMap (cos t • n)=massLinear (cos t • n) from rfl,
    ←show massMap (sin t • v)=massLinear (sin t • v) from rfl,real_mass_smul,real_mass_smul]

theorem tangent_mass (n v:E6)(t:ℝ):
    massMap (circleTangent n v t)=(-sin t:ℂ) • massMap n+(cos t:ℂ) • massMap v:=by
  change massLinear (_+_)=_
  rw [map_add,←show massMap (-sin t • n)=massLinear (-sin t • n) from rfl,
    ←show massMap (cos t • v)=massLinear (cos t • v) from rfl,real_mass_smul,real_mass_smul]
  norm_cast

theorem circle_derivative (n v:E6)(t:ℝ):
    HasDerivAt (circleDir n v) (circleTangent n v t) t:=
  ((Real.hasDerivAt_cos t).smul_const n).add ((Real.hasDerivAt_sin t).smul_const v)

theorem actual_mass_circle_derivative (n v:E6)(t:ℝ):
    HasDerivAt (fun t=>massMap (circleDir n v t)) (massMap (circleTangent n v t)) t:=
  (actual_mass_derivative _).comp_hasDerivAt t (circle_derivative n v t)

theorem K_star {n v:E6}(orth:inner ℝ n v=0):
    (leftMaurer n v)ᴴ= -(leftMaurer n v):=by
  unfold leftMaurer
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,tangent_right_swap orth,neg_neg]

theorem K_square {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0):
    leftMaurer n v*leftMaurer n v= -(1:M4):=by
  have H:(leftMaurer n v)ᴴ*leftMaurer n v=1:=by
    unfold leftMaurer
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [show (massMap v)ᴴ*massMap n*((massMap n)ᴴ*massMap v)=
      (massMap v)ᴴ*(massMap n*(massMap n)ᴴ)*massMap v by simp only [Matrix.mul_assoc]]
    rw [unitary_right hn,Matrix.mul_one,unitary_left hv]
  rw [K_star orth,neg_mul] at H
  simpa only [neg_neg] using congrArg Neg.neg H

theorem circle_maurer {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(t:ℝ):
    (massMap (circleDir n v t))ᴴ*massMap (circleTangent n v t)=leftMaurer n v:=by
  rw [circle_mass,tangent_mass,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,map_neg,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,unitary_left hn,unitary_left hv]
  rw [show (massMap v)ᴴ*massMap n= -((massMap n)ᴴ*massMap v) by
    rw [tangent_right_swap orth,neg_neg]]
  simp only [smul_neg]
  unfold leftMaurer
  have H:((cos t:ℂ)^2+(sin t:ℂ)^2)=1:=by exact_mod_cast cos_sq_add_sin_sq t
  -- combine coefficients of I and the Maurer generator
  calc
    _=((cos t:ℂ)*(-sin t)+(sin t:ℂ)*cos t) • (1:M4)+
      ((cos t:ℂ)^2+(sin t:ℂ)^2) • ((massMap n)ᴴ*massMap v):=by module
    _=_:=by rw [H,one_smul,show (cos t:ℂ)*(-sin t)+(sin t:ℂ)*cos t=0 by ring,zero_smul,zero_add]

#print axioms circle_norm
#print axioms actual_mass_circle_derivative
#print axioms K_square
#print axioms circle_maurer
end AdS5CFT4.Moduli.YukawaWinding.Berry
