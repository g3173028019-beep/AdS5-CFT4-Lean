import AdS5CFT4.Perturbative.TorusC111PairSum
/-! Actual first and second coordinate derivatives of a single
normalized Green momentum coefficient in complex-structure
space. The zero momentum is handled separately; no distributional
differentiation of the torus position field is needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex Filter
open scoped Topology UpperHalfPlane

def realD(m n x y:ℝ):ℝ:=(m*x+n)^2+(m*y)^2
def coeffXY(m n x y:ℝ):ℝ:=y/(Real.pi*realD m n x y)
def coeffX(m n x y:ℝ):ℝ:=-(2*m*y/Real.pi)*(m*x+n)/(realD m n x y)^2
def coeffY(m n x y:ℝ):ℝ:=(Real.pi*realD m n x y)⁻¹-
  (2*m^2/Real.pi)*y^2/(realD m n x y)^2

theorem realD_cont_x(m n y:ℝ):Continuous (fun x=>realD m n x y):=by unfold realD;fun_prop
theorem realD_cont_y(m n x:ℝ):Continuous (fun y=>realD m n x y):=by unfold realD;fun_prop

theorem realD_dx(m n x y:ℝ):HasDerivAt (fun x=>realD m n x y) (2*m*(m*x+n)) x:=by
  have H:=((hasDerivAt_const x m).mul (hasDerivAt_id x)).add_const n
  convert (H.pow 2).add (hasDerivAt_const x ((m*y)^2)) using 1
  · ext t
    simp [realD]
  · simp <;> ring

theorem realD_dy(m n x y:ℝ):HasDerivAt (fun y=>realD m n x y) (2*m^2*y) y:=by
  have H:=((hasDerivAt_const y m).mul (hasDerivAt_id y)).pow 2
  convert (hasDerivAt_const y ((m*x+n)^2)).add H using 1
  · ext t
    simp [realD]
  · simp <;> ring

theorem coeff_dx(m n x y:ℝ)(h:realD m n x y≠0):
    HasDerivAt (fun x=>coeffXY m n x y) (coeffX m n x y) x:=by
  have H:Real.pi*realD m n x y≠0:=mul_ne_zero Real.pi_ne_zero h
  have D:=
    ((hasDerivAt_const x Real.pi).mul (realD_dx m n x y))
  convert (hasDerivAt_const x y).div D H using 1
  · rfl
  · unfold coeffX
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq]
    field_simp [Real.pi_ne_zero,h]
    ring

theorem coeff_dy(m n x y:ℝ)(h:realD m n x y≠0):
    HasDerivAt (fun y=>coeffXY m n x y) (coeffY m n x y) y:=by
  have H:Real.pi*realD m n x y≠0:=mul_ne_zero Real.pi_ne_zero h
  have D:=((hasDerivAt_const y Real.pi).mul (realD_dy m n x y))
  convert (hasDerivAt_id y).div D H using 1
  · rfl
  · unfold coeffY
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq]
    field_simp [Real.pi_ne_zero,h]
    ring

def coeffXX(m n x y:ℝ):ℝ:= -2*m^2*y/(Real.pi*(realD m n x y)^2)+
  8*m^2*y*(m*x+n)^2/(Real.pi*(realD m n x y)^3)
def coeffYY(m n x y:ℝ):ℝ:= -6*m^2*y/(Real.pi*(realD m n x y)^2)+
  8*m^4*y^3/(Real.pi*(realD m n x y)^3)

theorem coeffX_dx(m n x y:ℝ)(h:realD m n x y≠0):
    HasDerivAt (fun x=>coeffX m n x y) (coeffXX m n x y) x:=by
  have U:HasDerivAt (fun t=>m*t+n) m x:=by
    convert ((hasDerivAt_id x).const_mul m).add_const n using 1 <;> simp
  have D:=(realD_dx m n x y).pow 2
  convert ((hasDerivAt_const x (-(2*m*y/Real.pi))).mul U).div D (pow_ne_zero _ h) using 1
  · rfl
  · unfold coeffXX
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq]
    field_simp [Real.pi_ne_zero,h]
    ring

theorem coeffY_dy(m n x y:ℝ)(h:realD m n x y≠0):
    HasDerivAt (fun y=>coeffY m n x y) (coeffYY m n x y) y:=by
  have D:=((hasDerivAt_const y Real.pi).mul (realD_dy m n x y))
  have A:=D.inv (mul_ne_zero Real.pi_ne_zero h)
  have B:=((hasDerivAt_const y (2*m^2/Real.pi)).mul ((hasDerivAt_id y).pow 2)).div
    ((realD_dy m n x y).pow 2) (pow_ne_zero _ h)
  convert A.sub B using 1
  · rfl
  · unfold coeffYY
    simp only [Pi.mul_apply,Pi.pow_apply,id_eq]
    field_simp [Real.pi_ne_zero,h]
    ring

theorem coeff_harmonic(m n x y:ℝ)(h:realD m n x y≠0):coeffXX m n x y+coeffYY m n x y=0:=by
  unfold coeffXX coeffYY
  field_simp [Real.pi_ne_zero,h]
  unfold realD
  ring

theorem coeff_x_second(m n x y:ℝ)(h:realD m n x y≠0):
    deriv (fun x=>deriv (fun t=>coeffXY m n t y) x) x=coeffXX m n x y:=by
  have N:∀ᶠ t in 𝓝 x,realD m n t y≠0:=
    (realD_cont_x m n y).continuousAt.eventually_ne h
  have E:(deriv (fun t=>coeffXY m n t y))=ᶠ[𝓝 x] (fun t=>coeffX m n t y):=by
    filter_upwards [N] with t ht
    exact (coeff_dx m n t y ht).deriv
  rw [E.deriv_eq]
  exact (coeffX_dx m n x y h).deriv

theorem coeff_y_second(m n x y:ℝ)(h:realD m n x y≠0):
    deriv (fun y=>deriv (fun t=>coeffXY m n x t) y) y=coeffYY m n x y:=by
  have N:∀ᶠ t in 𝓝 y,realD m n x t≠0:=
    (realD_cont_y m n x).continuousAt.eventually_ne h
  have E:(deriv (fun t=>coeffXY m n x t))=ᶠ[𝓝 y] (fun t=>coeffY m n x t):=by
    filter_upwards [N] with t ht
    exact (coeff_dy m n x t ht).deriv
  rw [E.deriv_eq]
  exact (coeffY_dy m n x y h).deriv

#print axioms coeff_x_second
#print axioms coeff_y_second
#print axioms coeff_harmonic
end AdS5CFT4.Perturbative.Torus
