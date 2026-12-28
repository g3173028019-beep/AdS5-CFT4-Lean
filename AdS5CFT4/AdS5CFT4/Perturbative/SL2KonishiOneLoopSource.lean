import AdS5CFT4.Perturbative.SL2KonishiOneLoopGaudin
import AdS5CFT4.Perturbative.SL2FiniteGExteriorRapidity

/-! Selected one-loop source jet in x=g². On the stationary
u(x)=u0+4√3 x/3 path the physical phase has p'=-√3.
The actual regular h at opposite roots is d/(d-i)*(1+A m)^2/(1+A)^2
times inverse dressing; here A=(x^+)^{-1}(x^-)^{-1}, A'=3,
and m=exp(ip), while dressing has no first-order coefficient.
We measure the derivatives of the explicit first-order-matching
rational models (rather than presupposing the final OPE coefficient).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real Complex MagnonRep

def pPath(x:ℝ):ℝ:=weakP x (uPath x)

theorem pPath_deriv:HasDerivAt pPath (-Real.sqrt 3) 0:=by
  have U:HasDerivAt uPath (4*Real.sqrt 3/3) 0:=u_tangent
  have Z:uPath 0=u0:=by simp [uPath]
  have A:HasDerivAt pTree (-3) (uPath 0):=by rw [Z,←tree_p_slope_u0];exact pTree_deriv _ u0pos.ne'
  have C:DifferentiableAt ℝ (fun x:ℝ=>pCoefficient (uPath x)) 0:=(pCoefficient_differentiable _).comp 0 U.differentiableAt
  have F:HasDerivAt (fun x:ℝ=>x*pCoefficient (uPath x)) (3*Real.sqrt 3) 0:=by
    convert (hasDerivAt_id (0:ℝ)).mul C.hasDerivAt using 1
    · rfl
    · simp [Z,pCoefficient_u0]
  convert (A.comp 0 U).add F using 1
  · rfl
  · ring

theorem pPath_zero:pPath 0=pTree u0:=by simp [pPath,weakP,uPath]

theorem p0cos:Real.cos (pPath 0)= -1/2:=by
  rw [pPath_zero]
  have E:=congrArg Complex.re (phase_marker _ u0pos.ne')
  rw [marker_u0,BetheFiniteG.phase_components_real] at E
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.add_im,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,cubicMarker,root3] at E
  norm_num at E
  linarith

theorem p0sin:Real.sin (pPath 0)=Real.sqrt 3/2:=by
  rw [pPath_zero]
  have E:=congrArg Complex.im (phase_marker _ u0pos.ne')
  rw [marker_u0,BetheFiniteG.phase_components_real] at E
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.add_im,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,cubicMarker,root3] at E
  norm_num at E
  exact E

theorem cPath_deriv:HasDerivAt (fun x=>Real.cos (pPath x)) (3/2) 0:=by
  have A:=(Real.hasDerivAt_cos (pPath 0)).comp 0 pPath_deriv
  convert A using 1
  · rfl
  · rw [p0sin]
    nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]

theorem sPath_deriv:HasDerivAt (fun x=>Real.sin (pPath x)) (Real.sqrt 3/2) 0:=by
  have A:=(Real.hasDerivAt_sin (pPath 0)).comp 0 pPath_deriv
  convert A using 1
  · rfl
  · rw [p0cos];ring

def aPath(x:ℝ):ℝ:=x/den (uPath x)
theorem aPath_zero:aPath 0=0:=by simp [aPath]
theorem aPath_deriv:HasDerivAt aPath 3 0:=by
  have U:HasDerivAt uPath (4*Real.sqrt 3/3) 0:=u_tangent
  have Z:uPath 0=u0:=by simp [uPath]
  have C:=(den_deriv (uPath 0)).comp 0 U
  have A:=(hasDerivAt_id (0:ℝ)).div C (denpos (uPath 0)).ne'
  convert A using 1
  · rfl
  · change _=(1*den (uPath 0)-0*(2*uPath 0*(4*Real.sqrt 3/3)))/(den (uPath 0))^2
    rw [Z,den_u0];norm_num

def quad(a b c x:ℝ):ℝ:=a+b*x+c*x^2

theorem quad_jet(a b c:ℝ):HasDerivAt (quad a b c) b 0:=by
  have A:HasDerivAt (fun x:ℝ=>b*x) b 0:=by simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul b
  have B:HasDerivAt (fun x:ℝ=>c*x^2) 0 0:=by
    convert ((hasDerivAt_id (0:ℝ)).pow 2).const_mul c using 1 <;>norm_num
  convert ((hasDerivAt_const (0:ℝ) a).add A).add B using 1
  · rfl
  · ring

def baseR(x:ℝ):ℝ:=quad (1/3) (16/3) (64/3) x/quad (4/3) (16/3) (64/3) x
def baseI(x:ℝ):ℝ:=quad (Real.sqrt 3/3) (8*Real.sqrt 3/3) 0 x/quad (4/3) (16/3) (64/3) x
def zR(x:ℝ):ℝ:=quad 1 (-3) (-9/2) x/quad 1 6 9 x
def zI(x:ℝ):ℝ:=quad 0 (3*Real.sqrt 3) (-9*Real.sqrt 3/2) x/quad 1 6 9 x
def muPath(x:ℝ):ℝ:=quad 1 (-6) 9 x/quad 1 3 9 x

theorem actual_base_components(x:ℝ):
    baseR x=(2*uPath x)^2/(1+(2*uPath x)^2) ∧ baseI x=2*uPath x/(1+(2*uPath x)^2):=by
  have S:Real.sqrt 3^2=3:=Real.sq_sqrt (by norm_num)
  have E:(2*uPath x)^2=quad (1/3) (16/3) (64/3) x:=by
    unfold uPath u0 quad
    linear_combination ((1/9:ℝ)+(16/9)*x+(64/9)*x^2)*S
  have F:2*uPath x=quad (Real.sqrt 3/3) (8*Real.sqrt 3/3) 0 x:=by unfold uPath u0 quad;ring
  have D:1+quad (1/3) (16/3) (64/3) x=quad (4/3) (16/3) (64/3) x:=by unfold quad;ring
  rw [E,D,F]
  exact ⟨rfl,rfl⟩

theorem actual_frozen_Z_components(x:ℝ):
    zR x=(((1+3*x*cubicMarker:ℂ)^2)/(1+3*x)^2).re ∧
    zI x=(((1+3*x*cubicMarker:ℂ)^2)/(1+3*x)^2).im:=by
  -- actual rational factor, with m frozen at m0 for the first coefficient
  have E:((1+3*(x:ℂ))^2)=((quad 1 6 9 x:ℝ):ℂ):=by unfold quad;push_cast;ring
  rw [E,Complex.div_ofReal_re,Complex.div_ofReal_im]
  unfold zR zI quad
  constructor <;> congr 1
  · unfold cubicMarker root3
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    norm_num
    linear_combination ((9/4:ℝ)*x^2)*(Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ)))
  · unfold cubicMarker root3
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    norm_num <;>ring

theorem baseR_zero:baseR 0=1/4:=by norm_num [baseR,quad]
theorem baseI_zero:baseI 0=Real.sqrt 3/4:=by unfold baseI quad;ring
theorem zR_zero:zR 0=1:=by norm_num [zR,quad]
theorem zI_zero:zI 0=0:=by norm_num [zI,quad]
theorem mu_zero:muPath 0=1:=by norm_num [muPath,quad]

theorem baseR_deriv:HasDerivAt baseR 3 0:=by
  convert (quad_jet (1/3) (16/3) (64/3)).div (quad_jet (4/3) (16/3) (64/3)) (by norm_num [quad]) using 1
  · rfl
  · norm_num [quad]

theorem baseI_deriv:HasDerivAt baseI (Real.sqrt 3) 0:=by
  convert (quad_jet (Real.sqrt 3/3) (8*Real.sqrt 3/3) 0).div (quad_jet (4/3) (16/3) (64/3)) (by norm_num [quad]) using 1
  · rfl
  · simp [quad] <;>ring

theorem zR_deriv:HasDerivAt zR (-9) 0:=by
  convert (quad_jet 1 (-3) (-9/2)).div (quad_jet 1 6 9) (by norm_num [quad]) using 1
  · rfl
  · norm_num [quad]

theorem zI_deriv:HasDerivAt zI (3*Real.sqrt 3) 0:=by
  convert (quad_jet 0 (3*Real.sqrt 3) (-9*Real.sqrt 3/2)).div (quad_jet 1 6 9) (by norm_num [quad]) using 1
  · rfl
  · simp [quad]

theorem mu_deriv:HasDerivAt muPath (-9) 0:=by
  convert (quad_jet 1 (-6) 9).div (quad_jet 1 3 9) (by norm_num [quad]) using 1
  · rfl
  · norm_num [quad]

def hR(x:ℝ):ℝ:=baseR x*zR x-baseI x*zI x
def hI(x:ℝ):ℝ:=baseR x*zI x+baseI x*zR x

theorem hR_deriv:HasDerivAt hR (-3/2) 0:=by
  convert (baseR_deriv.mul zR_deriv).sub (baseI_deriv.mul zI_deriv) using 1
  · rfl
  · rw [baseR_zero,baseI_zero,zR_zero,zI_zero]
    nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]

theorem hI_deriv:HasDerivAt hI (-Real.sqrt 3/2) 0:=by
  convert (baseR_deriv.mul zI_deriv).add (baseI_deriv.mul zR_deriv) using 1
  · rfl
  · rw [baseR_zero,baseI_zero,zR_zero,zI_zero]
    ring

#print axioms actual_base_components
#print axioms actual_frozen_Z_components
#print axioms hR_deriv
#print axioms hI_deriv
end AdS5CFT4.Perturbative.SL2TreeHexagon
