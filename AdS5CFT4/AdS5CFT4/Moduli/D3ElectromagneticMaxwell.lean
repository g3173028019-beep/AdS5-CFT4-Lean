import AdS5CFT4.Moduli.D3ElectromagneticConstitutive
import AdS5CFT4.Gauge.SmoothSpacetime
/-! Covariance of the original local nonlinear electromagnetic
Hamilton equations in the actual four real coordinates, for
constant τ and a fixed flat Einstein orthonormal frame. We use
F_{0i}=E_i (as in the original F4), hence Bianchi is ∂t B=curl E
and the conjugate Hamilton equation is ∂t D=−curl H. The standard
canonical Abelian Hamilton evolution and Bianchi are physical
inputs; their nonlinear constitutive functions were derived here
from the true D3 Legendre transform. No global charge or PDE
existence/quantum duality is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real UpperHalfPlane Gauge
open scoped MatrixGroups UpperHalfPlane
abbrev Field:=Point→Vec

def C1Field(f:Field):Prop:=∀i:Fin 3,ContDiff ℝ 1 (fun x:Point=>f x i)
def linVec(a b:ℝ)(u v:Vec):Vec:=fun i=>a*u i+b*v i
def linField(a b:ℝ)(u v:Field):Field:=fun x=>linVec a b (u x) (v x)
def dCoord(f:Field)(μ:Space)(i:Fin 3)(x:Point):ℝ:=
    fderiv ℝ (fun x:Point=>f x i) x (direction μ)
def dtField(f:Field)(x:Point):Vec:=fun i=>dCoord f 0 i x
def curlField(f:Field)(x:Point):Vec:=
    ![dCoord f 2 2 x-dCoord f 3 1 x,
      dCoord f 3 0 x-dCoord f 1 2 x,
      dCoord f 1 1 x-dCoord f 2 0 x]
def divField(f:Field)(x:Point):ℝ:=dCoord f 1 0 x+dCoord f 2 1 x+dCoord f 3 2 x

theorem linear_C1(a b:ℝ){f g:Field}(hf:C1Field f)(hg:C1Field g):C1Field (linField a b f g):=by
  intro i
  exact (contDiff_const.mul (hf i)).add (contDiff_const.mul (hg i))

theorem original_linear_derivative(a b:ℝ){f g:Field}(hf:C1Field f)(hg:C1Field g)(μ:Space)(i:Fin 3)(x:Point):
    dCoord (linField a b f g) μ i x=a*dCoord f μ i x+b*dCoord g μ i x:=by
  have F:HasFDerivAt (fun p:Point=>f p i) (fderiv ℝ (fun p:Point=>f p i) x) x:=((hf i).differentiable (by norm_num) x).hasFDerivAt
  have G:HasFDerivAt (fun p:Point=>g p i) (fderiv ℝ (fun p:Point=>g p i) x) x:=((hg i).differentiable (by norm_num) x).hasFDerivAt
  unfold dCoord linField linVec
  change (fderiv ℝ ((fun x=>a*f x i)+(fun x=>b*g x i)) x) (direction μ)=_
  rw [((F.const_mul a).add (G.const_mul b)).fderiv]
  rfl

theorem time_linear(a b:ℝ){f g:Field}(hf:C1Field f)(hg:C1Field g)(x:Point):
    dtField (linField a b f g) x=linVec a b (dtField f x) (dtField g x):=by
  funext i;exact original_linear_derivative a b hf hg _ _ _
theorem curl_linear(a b:ℝ){f g:Field}(hf:C1Field f)(hg:C1Field g)(x:Point):
    curlField (linField a b f g) x=linVec a b (curlField f x) (curlField g x):=by
  funext i;fin_cases i <;>norm_num [curlField,linVec,original_linear_derivative a b hf hg] <;>ring

theorem div_linear(a b:ℝ){f g:Field}(hf:C1Field f)(hg:C1Field g)(x:Point):
    divField (linField a b f g) x=a*divField f x+b*divField g x:=by
  unfold divField;rw [original_linear_derivative a b hf hg,original_linear_derivative a b hf hg,original_linear_derivative a b hf hg];ring

def EField(τ:ℍ)(d b:Field):Field:=fun x=>physicalEFrom τ.im τ.re (d x) (b x)
def HField(τ:ℍ)(d b:Field):Field:=fun x=>physicalMagFrom τ.im τ.re (d x) (b x)

structure ClassicalSolution(τ:ℍ)(d b:Field):Prop where
  dC:C1Field d
  bC:C1Field b
  eC:C1Field (EField τ d b)
  hC:C1Field (HField τ d b)
  ampere:∀x,dtField d x= -curlField (HField τ d b) x
  bianchi:∀x,dtField b x=curlField (EField τ d b) x
  gauss:∀x,divField d x=0
  magneticGauss:∀x,divField b x=0

def transformDField(M:SL(2,ℤ))(d b:Field):Field:=linField (M 0 0:ℤ) (M 0 1:ℤ) d b
def transformBField(M:SL(2,ℤ))(d b:Field):Field:=linField (M 1 0:ℤ) (M 1 1:ℤ) d b

theorem electric_field_covariance(M:SL(2,ℤ))(τ:ℍ)(d b:Field):
    EField (M • τ) (transformDField M d b) (transformBField M d b)=
      linField (M 1 1:ℤ) (-(M 1 0:ℤ)) (EField τ d b) (HField τ d b):=by
  funext x i
  have H:=(actual_constitutive_SL2Z M τ (d x) (b x) i).1
  change physicalEFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M (d x) (b x)) (MB M (d x) (b x)) i=_
  rw [H]
  unfold linField linVec EField HField
  ring

theorem magnetic_field_covariance(M:SL(2,ℤ))(τ:ℍ)(d b:Field):
    HField (M • τ) (transformDField M d b) (transformBField M d b)=
      linField (-(M 0 1:ℤ)) (M 0 0:ℤ) (EField τ d b) (HField τ d b):=by
  funext x i
  have H:=(actual_constitutive_SL2Z M τ (d x) (b x) i).2
  change physicalMagFrom (M • τ:ℍ).im (M • τ:ℍ).re (ED M (d x) (b x)) (MB M (d x) (b x)) i=_
  rw [H]
  rfl

/-- Every actual C1 solution of the nonlinear classical D3
Hamilton equations transforms to a solution with transformed
constant axio-dilaton. This is a local covariance, not existence. -/
theorem nonlinear_Maxwell_SL2Z(M:SL(2,ℤ))(τ:ℍ){d b:Field}(S:ClassicalSolution τ d b):
    ClassicalSolution (M • τ) (transformDField M d b) (transformBField M d b):=by
  refine ⟨linear_C1 _ _ S.dC S.bC,linear_C1 _ _ S.dC S.bC,?_,?_,?_,?_,?_,?_⟩
  · rw [electric_field_covariance];exact linear_C1 _ _ S.eC S.hC
  · rw [magnetic_field_covariance];exact linear_C1 _ _ S.eC S.hC
  · intro x
    rw [magnetic_field_covariance,transformDField,time_linear _ _ S.dC S.bC,curl_linear _ _ S.eC S.hC,S.ampere,S.bianchi]
    funext i; simp [linVec,Pi.neg_apply] <;>ring
  · intro x
    rw [electric_field_covariance,transformBField,time_linear _ _ S.dC S.bC,curl_linear _ _ S.eC S.hC,S.ampere,S.bianchi]
    funext i;simp [linVec,Pi.neg_apply] <;>ring
  · intro x;rw [transformDField,div_linear _ _ S.dC S.bC,S.gauss,S.magneticGauss];ring
  · intro x;rw [transformBField,div_linear _ _ S.dC S.bC,S.gauss,S.magneticGauss];ring
#print axioms original_linear_derivative
#print axioms nonlinear_Maxwell_SL2Z
end AdS5CFT4.Moduli.D3BornInfeld
