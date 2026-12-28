import AdS5CFT4.Moduli.RGGPPZFlow
/-! Selected two-real-scalar GPPZ consistent sector, normalized as
R−(∂φ)²/2−(∂η)²/2−V. Canonical η is twice the original σ.
U=−3/L(cosh(φ/√3)+cosh η); V=|∂U|²/2−U²/3.
Independent physical truncation input: Girardello et al.
hep-th/9909047 and Bianchi–DeWolfe–Freedman–Pilch
hep-th/0009156 (inert scalar effective mass and pole tower).
At η=0 this is the already exactly checked one-scalar background.
We take actual ordinary derivatives of the two-scalar potential;
no active graviton mixing is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real
open AdS5CFT4.Moduli.RGWall.GPPZ

def Ufull(L x y:ℝ):ℝ:= -3/L*(cosh (x/sqrt 3)+cosh y)
def Uy(L y:ℝ):ℝ:= -3/L*sinh y
def Uyy(L y:ℝ):ℝ:= -3/L*cosh y
def Vfull(L x y:ℝ):ℝ:=((U1 L x)^2+(Uy L y)^2)/2-(Ufull L x y)^2/3
def Vy(L x y:ℝ):ℝ:=Uy L y*Uyy L y-2/3*(Ufull L x y*Uy L y)

theorem U_actual_x {L:ℝ}(hl:0<L)(x y:ℝ):
    HasDerivAt (fun t=>Ufull L t y) (U1 L x) x:=by
  have E:(fun t=>Ufull L t y)=fun t=>U L t+(-3/L)*(cosh y-1):=by
    funext t;unfold Ufull U;ring
  rw [E]
  exact (U_jet hl x).add_const _
theorem U_actual_y(L x y:ℝ):HasDerivAt (Ufull L x) (Uy L y) y:=by
  unfold Ufull Uy
  convert (((hasDerivAt_cosh y).const_add (cosh (x/sqrt 3))).const_mul (-3/L)) using 1
theorem Uy_actual(L y:ℝ):HasDerivAt (Uy L) (Uyy L y) y:=(hasDerivAt_sinh y).const_mul _
theorem Uyy_actual(L y:ℝ):HasDerivAt (Uyy L) (Uy L y) y:=(hasDerivAt_cosh y).const_mul _

theorem V_actual_y(L x y:ℝ):HasDerivAt (Vfull L x) (Vy L x y) y:=by
  unfold Vfull Vy
  apply ((((Uy_actual L y).pow 2).const_add ((U1 L x)^2)).div_const 2).sub
    (((U_actual_y L x y).pow 2).div_const 3) |>.congr_deriv
  ring

theorem correct_truncation(L x:ℝ):
    Ufull L x 0=U L x ∧ Vfull L x 0=V L x ∧ Vy L x 0=0:=by
  simp [Ufull,U,Vfull,V,Vy,Uy]
  ring <;>simp

/-- Actual inert Hessian with the active field held arbitrary,
not only the AdS fixed point. Its mixed first jet is identically zero. -/
theorem inert_hessian {L:ℝ}(hl:0<L)(x:ℝ):
    HasDerivAt (Vy L x) ((3-6*cosh (x/sqrt 3))/L^2) 0:=by
  unfold Vy
  have D:=((Uy_actual L 0).mul (Uyy_actual L 0)).sub
    (((U_actual_y L x 0).mul (Uy_actual L 0)).const_mul (2/3))
  apply D.congr_deriv
  norm_num [Uy,Uyy,Ufull]
  field_simp [hl.ne'] <;>ring

theorem mixed_jet(L x:ℝ):HasDerivAt (fun t=>Vy L t 0) 0 x:=by
  have E:(fun t=>Vy L t 0)=fun _=>0:=funext fun t=>(correct_truncation L t).2.2
  rw [E];exact hasDerivAt_const _ _

def inertMass(L u:ℝ):ℝ:=(3-6*cosh (phi L u/sqrt 3))/L^2
theorem actual_mass_profile {L u:ℝ}(hl:0<L)(hu:0<u):
    inertMass L u= -3*(4-3*gap L u)/(L^2*gap L u):=by
  unfold inertMass
  rw [(actual_cosh_sinh hl hu).1]
  have E:Z L u^2=1-gap L u:=by unfold gap;ring
  rw [E]
  field_simp [hl.ne',(gap_pos hl hu).ne'] <;>ring

/-- Original canonical scalar stress linearization in the inert
field: at vanishing inert background, its gradient stress is
quadratic and the potential's inert first derivative is actually
zero. Arbitrary local inert gradient and metric components. -/
def stressInert(L x g Fx Fy Kx Ky Gactive Ginert y t:ℝ):ℝ:=
  Fx*Fy+t^2*Kx*Ky-g*((Gactive+t^2*Ginert)/2+Vfull L x (t*y))

theorem linear_stress_zero(L x g Fx Fy Kx Ky Gactive Ginert y:ℝ):
    HasDerivAt (stressInert L x g Fx Fy Kx Ky Gactive Ginert y) 0 0:=by
  have A:=((hasDerivAt_id' (0:ℝ)).pow 2)
  have C:HasDerivAt (fun t:ℝ=>t*y) y 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const y
  have B:=(V_actual_y L x 0).comp_of_eq 0 C (by simp)
  have D:=((A.const_mul (Kx*Ky)).const_add (Fx*Fy)).sub
    ((((A.const_mul Ginert).const_add Gactive).div_const 2 |>.add B).const_mul g)
  convert D using 1
  · funext t;unfold stressInert;simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply,Function.comp_apply,id_eq];ring
  · simp [(correct_truncation L x).2.2]

#print axioms U_actual_x
#print axioms inert_hessian
#print axioms mixed_jet
#print axioms actual_mass_profile
#print axioms linear_stress_zero
end AdS5CFT4.Gauge.GPPZInert
