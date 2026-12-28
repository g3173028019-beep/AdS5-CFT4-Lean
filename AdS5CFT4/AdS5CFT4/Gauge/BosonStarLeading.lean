import AdS5CFT4.Gauge.BosonStarMatter
/-! Actual normalizable massless l=0 global-AdS ground mode and original
Einstein second-order perturbation. Amplitude is the canonical real
radial modulus at r=0; the boundary time fixes d(∞)=0. The coefficients
are expansions, not a claimed finite-amplitude nonlinear solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real

def F0(r:ℝ):ℝ:=1+r^2
def ground(r:ℝ):ℝ:=1/F0 r^2
def ground1(r:ℝ):ℝ:= -4*r/F0 r^3
def ground2(r:ℝ):ℝ:= -4/F0 r^3+24*r^2/F0 r^4
def d2(r:ℝ):ℝ:=1/(3*F0 r^4)
def d21(r:ℝ):ℝ:= -8*r/(3*F0 r^5)
def d22(r:ℝ):ℝ:= -8/(3*F0 r^5)+80*r^2/(3*F0 r^6)
def m2(r:ℝ):ℝ:=2*r^4*(r^2+3)/(9*F0 r^3)
def m21(r:ℝ):ℝ:=8*r^3/(3*F0 r^4)
def m22(r:ℝ):ℝ:=8*r^2/F0 r^4-64*r^4/(3*F0 r^5)
def f2(r:ℝ):ℝ:= -2*r^2*(r^2+3)/(9*F0 r^3)

theorem F0_pos(r:ℝ):0<F0 r:=by unfold F0;positivity
theorem F0_jet(r:ℝ):HasDerivAt F0 (2*r) r:=by
  unfold F0
  convert ((hasDerivAt_id' r).pow 2).const_add 1 using 1 <;>ring

theorem ground_jet(r:ℝ):HasDerivAt ground (ground1 r) r:=by
  convert (hasDerivAt_const r (1:ℝ)).div ((F0_jet r).pow 2)
    (pow_ne_zero _ (F0_pos r).ne') using 1
  · unfold ground;rfl
  · unfold ground1;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'] <;>ring

theorem ground1_jet(r:ℝ):HasDerivAt ground1 (ground2 r) r:=by
  convert ((hasDerivAt_id' r).const_mul (-4)).div ((F0_jet r).pow 3)
    (pow_ne_zero _ (F0_pos r).ne') using 1
  · unfold ground1;rfl
  · unfold ground2;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'] <;>ring

theorem redshift_jet(r:ℝ):HasDerivAt d2 (d21 r) r:=by
  convert (hasDerivAt_const r (1:ℝ)).div (((F0_jet r).pow 4).const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne')) using 1
  · rfl
  · unfold d21;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'] <;>ring

theorem redshift_second(r:ℝ):HasDerivAt d21 (d22 r) r:=by
  convert ((hasDerivAt_id' r).const_mul (-8)).div (((F0_jet r).pow 5).const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne')) using 1
  · rfl
  · unfold d22;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'] <;>ring

theorem mass_jet(r:ℝ):HasDerivAt m2 (m21 r) r:=by
  have P:=((hasDerivAt_id' r).pow 4).const_mul (2:ℝ)
  have Q:=((hasDerivAt_id' r).pow 2).add_const 3
  convert (P.mul Q).div (((F0_jet r).pow 3).const_mul 9)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne')) using 1
  · rfl
  · unfold m21;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'];unfold F0;ring

theorem mass_second(r:ℝ):HasDerivAt m21 (m22 r) r:=by
  convert (((hasDerivAt_id' r).pow 3).const_mul (8:ℝ)).div
    (((F0_jet r).pow 4).const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne')) using 1
  · rfl
  · unfold m22;simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];field_simp [(F0_pos r).ne'] <;>ring

def flux(r:ℝ):ℝ:=r^3*F0 r*ground1 r
theorem actual_KG_ground(r:ℝ):
    deriv flux r+16*r^3/F0 r*ground r=0:=by
  have H:=(((hasDerivAt_id' r).pow 3).mul (F0_jet r)).mul (ground1_jet r)
  have E:deriv flux r=((3*r^2)*F0 r+r^3*(2*r))*ground1 r+r^3*F0 r*ground2 r:=by
    convert H.deriv using 1
    · rfl
    · simp only [Pi.pow_apply,Pi.mul_apply];norm_num <;>ring
  rw [E]
  unfold ground ground1 ground2
  field_simp [(F0_pos r).ne'];unfold F0;ring

theorem exact_second_order_constraints(r:ℝ):
    d21 r= -r/6*((ground1 r)^2+16*(ground r)^2/(F0 r)^2) ∧
    m21 r=r^3/6*(F0 r*(ground1 r)^2+16*(ground r)^2/F0 r):=by
  unfold d21 m21 ground ground1
  constructor <;>field_simp [(F0_pos r).ne'] <;>unfold F0 <;>ring

theorem true_mass_lapse {r:ℝ}(rp:0<r):f2 r= -m2 r/r^2:=by
  unfold f2 m2;field_simp [rp.ne',(F0_pos r).ne'] <;>ring

/-- The t,t and r,r original Einstein equations at the actual second
order, not just the Hamiltonian/redshift constraints. -/
def t2(r:ℝ):ℝ:=
   3*F0 r*d21 r/r+F0 r*d22 r+3*(2*r)*d21 r/2-
   3*(-m21 r/r^2+2*m2 r/r^3)/(2*r)-
   (-m22 r/r^2+4*m21 r/r^3-6*m2 r/r^4)/2

theorem actual_all_second_order_rows {r:ℝ}(rp:0<r):
    t2 r= -8*(ground r)^2/F0 r ∧
    t2 r-3*F0 r*d21 r/r=F0 r*(ground1 r)^2/2 ∧
    m21 r/r^3+F0 r*d21 r/r=0:=by
  unfold t2 d21 d22 m21 m22 m2 ground ground1
  constructor
  · field_simp [rp.ne',(F0_pos r).ne'];unfold F0;ring
  constructor <;>field_simp [rp.ne',(F0_pos r).ne'] <;>unfold F0 <;>ring

theorem exact_center:ground 0=1 ∧ ground1 0=0 ∧ m2 0=0 ∧ d21 0=0 ∧ f2 0=0:=by
  norm_num [ground,ground1,m2,d21,f2,F0]

#print axioms actual_KG_ground
#print axioms actual_all_second_order_rows
end AdS5CFT4.Gauge.BosonStar
