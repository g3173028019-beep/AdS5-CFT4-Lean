import AdS5CFT4.Gauge.BosonStarCharge
/-! At order ε³ the nonlinear target curvature and genuine ε² self-gravity
both contribute to the rotating canonical scalar's radial equation. For
r=0 amplitude ε and unit boundary clock, a polynomial in u=(1+r²)⁻¹
solves the inhomogeneous radial equation with ω=4−2ε²/3.
This is an explicit perturbative solution, not a global nonlinear existence
claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real Filter Set
open scoped Topology

def H(u:ℝ):ℝ:= -u^2+4/9*u^3+7/18*u^4+2/9*u^5-1/18*u^6
def H1(u:ℝ):ℝ:= -2*u+4/3*u^2+14/9*u^3+10/9*u^4-1/3*u^5
def H2(u:ℝ):ℝ:= -2+8/3*u+14/3*u^2+40/9*u^3-5/3*u^4

theorem H_jet(u:ℝ):HasDerivAt H (H1 u) u:=by
  have X:=hasDerivAt_id' u
  convert (((((X.pow 2).neg).add ((X.pow 3).const_mul (4/9))).add
    ((X.pow 4).const_mul (7/18))).add ((X.pow 5).const_mul (2/9))).sub
    ((X.pow 6).const_mul (1/18)) using 1
  · rfl
  · unfold H1;ring
theorem H1_jet(u:ℝ):HasDerivAt H1 (H2 u) u:=by
  have X:=hasDerivAt_id' u
  have P:=(X.const_mul (-2)).add ((X.pow 2).const_mul (4/3))
  have Q:= (P.add ((X.pow 3).const_mul (14/9))).add ((X.pow 4).const_mul (10/9))
  convert Q.sub ((X.pow 5).const_mul (1/3)) using 1
  · rfl
  · unfold H2;ring

def z1(r:ℝ):ℝ:= -2*r*z r^2
def z2(r:ℝ):ℝ:= -2*z r^2+8*r^2*z r^3
theorem z_jet(r:ℝ):HasDerivAt z (z1 r) r:=by
  convert (hasDerivAt_const r (1:ℝ)).div (F0_jet r) (F0_pos r).ne' using 1
  · rfl
  · unfold z1 z;ring
theorem z1_jet(r:ℝ):HasDerivAt z1 (z2 r) r:=by
  convert ((hasDerivAt_id' r).const_mul (-2)).mul ((z_jet r).pow 2) using 1
  · rfl
  · unfold z2 z1;simp only [Pi.pow_apply,Pi.mul_apply];ring

def h3(r:ℝ):ℝ:=H (z r)
def h31(r:ℝ):ℝ:=H1 (z r)*z1 r
def h32(r:ℝ):ℝ:=H2 (z r)*(z1 r)^2+H1 (z r)*z2 r
theorem h3_jet(r:ℝ):HasDerivAt h3 (h31 r) r:=(H_jet (z r)).comp r (z_jet r)
theorem h31_jet(r:ℝ):HasDerivAt h31 (h32 r) r:=by
  convert ((H1_jet (z r)).comp r (z_jet r)).mul (z1_jet r) using 1
  · rfl
  · unfold h32;change H2 (z r)*z1 r^2+H1 (z r)*z2 r = _;simp only [Function.comp_def];ring

def A(r:ℝ):ℝ:= -2/9*z r-2/9*(z r)^2+11/18*(z r)^3
def B(r:ℝ):ℝ:=2/9*(z r)^3+2/9*(z r)^4+7/18*(z r)^5
def A1(r:ℝ):ℝ:=(-2/9-4/9*z r+11/6*(z r)^2)*z1 r

theorem exact_metric_weight_coefficients(r:ℝ):
    A r=f2 r-d2 r*F0 r+F0 r*(ground r)^2/2 ∧
    B r=d2 r/F0 r-f2 r/F0 r^2+(ground r)^2/(2*F0 r):=by
  unfold A B z f2 d2 ground
  constructor <;>field_simp [(F0_pos r).ne'] <;>unfold F0 <;>ring

theorem A_jet(r:ℝ):HasDerivAt A (A1 r) r:=by
  have Z:=z_jet r
  convert ((Z.const_mul (-2/9)).sub ((Z.pow 2).const_mul (2/9))).add
    ((Z.pow 3).const_mul (11/18)) using 1
  · rfl
  · unfold A1;ring

def flux3(r:ℝ):ℝ:=r^3*(F0 r*h31 r+A r*ground1 r)
def wave3(r ω:ℝ):ℝ:=
  deriv flux3 r+r^3*(16/F0 r*h3 r+16*B r*ground r+8*ω/F0 r*ground r)-
   r^3*ground r*(F0 r*(ground1 r)^2-16*(ground r)^2/F0 r)/2

theorem actual_flux3(r:ℝ):deriv flux3 r=
    3*r^2*(F0 r*h31 r+A r*ground1 r)+
    r^3*(2*r*h31 r+F0 r*h32 r+A1 r*ground1 r+A r*ground2 r):=by
  have P:=((F0_jet r).mul (h31_jet r)).add ((A_jet r).mul (ground1_jet r))
  have D:=((hasDerivAt_id' r).pow 3).mul P
  convert D.deriv using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply];ring

theorem exact_cubic_radial_solution(r:ℝ):wave3 r (-2/3)=0:=by
  rw [wave3,actual_flux3]
  unfold h31 h32 h3 A A1 B H H1 H2 z1 z2 z ground ground1 ground2
  field_simp [(F0_pos r).ne']
  unfold F0
  ring

theorem fixed_center_cubic:h3 0=0 ∧ h31 0=0:=by norm_num [h3,h31,H,H1,z,z1,F0]

theorem normalizable_cubic:Tendsto h3 atTop (𝓝 0) ∧ Tendsto (fun r=>r^4*h3 r) atTop (𝓝 (-1)):=by
  have C:Continuous H:=by unfold H;fun_prop
  have E:(fun r=>r^4*h3 r)=(fun r=>(1-z r)^2*(-1+4/9*z r+7/18*(z r)^2+2/9*(z r)^3-1/18*(z r)^4)):=by
    funext r;unfold h3 H z;field_simp [(F0_pos r).ne'];unfold F0;ring
  have Cp:Continuous (fun u:ℝ=>(1-u)^2*(-1+4/9*u+7/18*u^2+2/9*u^3-1/18*u^4)):=by fun_prop
  refine ⟨?_,?_⟩
  · change Tendsto (fun r=>H (z r)) atTop (𝓝 0)
    simpa [H,Function.comp_def] using C.continuousAt.tendsto.comp z_top
  · rw [E]
    simpa [Function.comp_def] using Cp.continuousAt.tendsto.comp z_top

#print axioms exact_cubic_radial_solution
#print axioms normalizable_cubic
end AdS5CFT4.Gauge.BosonStar
