import AdS5CFT4.Moduli.D5GaugeRankThree
import AdS5CFT4.Localization.D5Wrapped
/-! Actual S^4 Killing one-form for the ambient 01 rotation.
Use the original hyperspherical metric and measured S^4 area of
the wrapped D5. Derive the pullback K=y₀dy₁−y₁dy₀ and its actual
exterior derivative from the embedding-coordinate derivatives,
then its norm in the orthonormal chart and its genuine angular
integrals. No spherical vector eigenvalue is supplied by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Real Set MeasureTheory Matrix Localization.D5Flux
open scoped BigOperators

abbrev V5:=Fin 5→ℝ
def dot5(x y:V5):ℝ:=∑i,x i*y i
def ambientRotation(t:ℝ)(y:V5):V5:=fun i=>
    if i=0 then cos t*y 0-sin t*y 1 else if i=1 then sin t*y 0+cos t*y 1 else y i
def ambientKilling(y:V5):V5:=fun i=>if i=0 then -y 1 else if i=1 then y 0 else 0

theorem actual_ambient_isometry(t:ℝ)(x y:V5):
    dot5 (ambientRotation t x) (ambientRotation t y)=dot5 x y:=by
  simp [dot5,ambientRotation,Fin.sum_univ_succ]
  linear_combination (x 0*y 0+x 1*y 1)*(sin_sq_add_cos_sq t)

theorem actual_ambient_generator(y:V5)(i:Fin 5):
    HasDerivAt (fun t=>ambientRotation t y i) (ambientKilling y i) 0:=by
  by_cases e:i=0
  · subst i
    simp only [ambientRotation,ambientKilling,ite_true]
    have H:=((hasDerivAt_cos (0:ℝ)).mul_const (y 0)).sub
      ((hasDerivAt_sin (0:ℝ)).mul_const (y 1))
    convert H using 1 <;>simp
  · by_cases h:i=1
    · subst i; simp only [ambientRotation,ambientKilling,show (1:Fin 5)≠0 by decide,ite_false,ite_true]
      have H:=((hasDerivAt_sin (0:ℝ)).mul_const (y 0)).add
        ((hasDerivAt_cos (0:ℝ)).mul_const (y 1))
      convert H using 1 <;>simp
    · simp [ambientRotation,ambientKilling,e,h]
      exact hasDerivAt_const 0 (y i)

theorem actual_Killing_dual(y u:V5):
    dot5 (ambientKilling y) u=y 0*u 1-y 1*u 0:=by
  simp [dot5,ambientKilling,Fin.sum_univ_succ]
  ring

def y0(A:ℝ):ℝ:=cos A
def y1(A B:ℝ):ℝ:=sin A*cos B

def K_A(A B:ℝ):ℝ:=y0 A*deriv (fun t=>y1 t B) A-y1 A B*deriv y0 A
def K_B(A B:ℝ):ℝ:=y0 A*deriv (y1 A) B-y1 A B*deriv (fun _=>y0 A) B

theorem K_A_true(A B:ℝ):K_A A B=cos B:=by
  have F:HasDerivAt (fun t=>y1 t B) (cos A*cos B) A:=(hasDerivAt_sin A).mul_const _
  have G:HasDerivAt y0 (-sin A) A:=hasDerivAt_cos A
  rw [K_A,F.deriv,G.deriv]
  unfold y0 y1
  linear_combination cos B*(sin_sq_add_cos_sq A)

theorem K_B_true(A B:ℝ):K_B A B= -(cos A*sin A*sin B):=by
  have F:HasDerivAt (y1 A) (sin A*(-sin B)) B:=(hasDerivAt_cos B).const_mul _
  rw [K_B,F.deriv,deriv_const]
  unfold y0 y1
  ring

theorem dK_true(A B:ℝ):
    deriv (fun t=>K_B t B) A-deriv (K_A A) B=2*(sin A)^2*sin B:=by
  have L:HasDerivAt (fun t=>K_B t B)
      (-((-sin A)*sin A+cos A*cos A)*sin B) A:=by
    rw [show (fun t=>K_B t B)=(fun t=> -(cos t*sin t*sin B)) from funext (fun t=>K_B_true t B)]
    convert (((hasDerivAt_cos A).mul (hasDerivAt_sin A)).mul_const (sin B)).neg using 1 <;>ring
  have R:HasDerivAt (K_A A) (-sin B) B:=by
    rw [show K_A A=cos from funext (fun t=>K_A_true A t)]
    exact hasDerivAt_cos B
  rw [L.deriv,R.deriv]
  linear_combination -(sin B)*(sin_sq_add_cos_sq A)

def k4(A B:ℝ):V4:=![cos B,-cos A*sin B,0,0]
def a4(A B:ℝ):V4:=![sin A*sin B,0,0,0]
def b4:V4:=![0,1,0,0]
def Dweight(A B:ℝ):ℝ:=(sin A)^2*(sin B)^2
def Kweight(A B:ℝ):ℝ:=1-Dweight A B

theorem actual_orthonormal_K{A:ℝ}(h: A∈Ioo (0:ℝ) π)(B:ℝ):
    k4 A B=![K_A A B,K_B A B/sin A,0,0]:=by
  ext i;fin_cases i <;>simp [k4,K_A_true,K_B_true]
  field_simp [(sin_pos_of_pos_of_lt_pi h.1 h.2).ne']

theorem actual_orthonormal_dK{A:ℝ}(h:A∈Ioo (0:ℝ) π)(B:ℝ):
    (2 • wedge (a4 A B) b4) 0 1=
      (deriv (fun t=>K_B t B) A-deriv (K_A A) B)/sin A:=by
  rw [dK_true]
  simp [wedge,a4,b4,Matrix.vecMulVec_apply]
  field_simp [(sin_pos_of_pos_of_lt_pi h.1 h.2).ne']

theorem actual_internal_gram(A B:ℝ):
    dot4 (k4 A B) (k4 A B)=Kweight A B ∧
    areaSq (a4 A B) b4=Dweight A B ∧ gram3 (a4 A B) b4 (k4 A B)=0:=by
  have C:cos A^2+sin A^2=1:=by nlinarith [sin_sq_add_cos_sq A]
  have D:cos B^2+sin B^2=1:=by nlinarith [sin_sq_add_cos_sq B]
  simp [dot4,k4,a4,b4,areaSq,gram3,Kweight,Dweight,Fin.sum_univ_four]
  constructor
  · linear_combination D + sin B^2*C
  constructor <;>ring

/-- Actual measured angular factor of the selected sq-norm:
the sphere's density is sin³ A sin² B sin C. Separate variables
without modifying the D5 angular measure. -/
def angularD:ℝ:= (∫ A in (0:ℝ)..π,(sin A)^5)*
    (∫ B in (0:ℝ)..π,(sin B)^4)*
    (∫ C in (0:ℝ)..π,sin C)*(∫ _ in (0:ℝ)..(2*π),(1:ℝ))
def angularK:ℝ:=fourArea-angularD

theorem actual_Dweight_density(A B C:ℝ):
    Dweight A B*jac A B C=(sin A)^5*(sin B)^4*sin C:=by unfold Dweight jac;ring

theorem actual_sin_five:(∫ A in (0:ℝ)..π,(sin A)^5)=16/15:=by
  convert integral_sin_pow_odd 2 using 1 <;>norm_num

theorem actual_sin_four:(∫ B in (0:ℝ)..π,(sin B)^4)=3*π/8:=by
  convert integral_sin_pow_even 2 using 1 <;>norm_num <;>ring

theorem actual_angularD:angularD=8*π^2/5:=by
  rw [angularD,actual_sin_five,actual_sin_four,integral_sin,intervalIntegral.integral_const]
  simp
  ring

theorem actual_angularK:angularK=16*π^2/15:=by
  rw [angularK,four_area,actual_angularD]
  ring

theorem actual_angular_ratio:4*angularD/angularK=6:=by
  rw [actual_angularD,actual_angularK]
  field_simp
  ring

#print axioms actual_ambient_isometry
#print axioms actual_ambient_generator
#print axioms dK_true
#print axioms actual_internal_gram
#print axioms actual_angular_ratio
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
