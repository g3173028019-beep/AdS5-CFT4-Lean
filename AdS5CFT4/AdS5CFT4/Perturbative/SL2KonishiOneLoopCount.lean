import AdS5CFT4.Perturbative.SL2TreeHexagonKonishi

/-! First perturbative jet of the true SL(2) source, x=g². The
leading shifted-root expansion is obtained from g(x^±+1/x^±)=u±i/2.
Write r=(x^±)⁻¹/g: U r=1+x r², so r_0=1/U and r_1=1/U³.
The physical BES contribution starts beyond x (source assumption,
historically independently bounded). We derive the first log-phase
coefficients from the literal inverse-root products, then use true
derivatives of the first-order phase-count model. No all-g root claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real Complex MagnonRep

def den(u:ℝ):ℝ:=u^2+1/4
def shiftPlus(u:ℝ):ℂ:=(u:ℂ)+I/2
def shiftMinus(u:ℝ):ℂ:=(u:ℂ)-I/2

theorem denpos(u:ℝ):0<den u:=by unfold den;positivity

theorem root_jet_unique {U r q:ℂ}(N:U≠0)(E:U*r=1)(F:U*q=r^2):
    r=U⁻¹ ∧ q=(U^3)⁻¹:=by
  have R:r=U⁻¹:=by
    apply mul_left_cancel₀ N
    rw [E,mul_inv_cancel₀ N]
  refine ⟨R,?_⟩
  apply mul_left_cancel₀ N
  rw [F,R]
  field_simp [N]


theorem inv_plus(u:ℝ):(shiftPlus u)⁻¹=shiftMinus u/(den u:ℂ):=by
  have N:(den u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (denpos u).ne'
  have D:shiftPlus u≠0:=by intro E;have T:=congrArg Complex.im E;simp [shiftPlus] at T
  apply (inv_eq_one_div _).trans
  apply (div_eq_div_iff D N).mpr
  unfold shiftPlus shiftMinus den
  push_cast
  linear_combination Complex.I_sq/4

theorem inv_minus(u:ℝ):(shiftMinus u)⁻¹=shiftPlus u/(den u:ℂ):=by
  have N:(den u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (denpos u).ne'
  have D:shiftMinus u≠0:=by intro E;have T:=congrArg Complex.im E;simp [shiftMinus] at T
  apply (inv_eq_one_div _).trans
  apply (div_eq_div_iff D N).mpr
  unfold shiftPlus shiftMinus den
  push_cast
  linear_combination Complex.I_sq/4

def pCoefficient(u:ℝ):ℝ:=2*u/(den u)^2
def SCoef(u v:ℝ):ℝ:=2*(u-v)/(den u*den v)

theorem momentum_coefficient(u:ℝ):
    (((shiftMinus u)⁻¹)^2-((shiftPlus u)⁻¹)^2).im=pCoefficient u:=by
  rw [inv_minus,inv_plus,div_pow,div_pow,←sub_div]
  unfold shiftPlus shiftMinus pCoefficient
  rw [show ((u:ℂ)+I/2)^2-((u:ℂ)-I/2)^2=I*(2*(u:ℂ)) by ring,
    ←Complex.ofReal_pow]
  rw [Complex.div_ofReal_im]
  simp [Complex.mul_im]

theorem scatter_coefficient(u v:ℝ):
    (-4*((shiftMinus u)⁻¹*(shiftPlus v)⁻¹)).im=SCoef u v:=by
  rw [inv_minus,inv_plus,div_mul_div_comm,←Complex.ofReal_mul]
  unfold shiftPlus shiftMinus SCoef
  rw [show -4*((((u:ℂ)+I/2)*((v:ℂ)-I/2))/(↑(den u*den v)))=
      (-4*((u:ℂ)+I/2)*((v:ℂ)-I/2))/(↑(den u*den v)) by ring]
  rw [Complex.div_ofReal_im]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.div_ofNat_im,Complex.div_ofNat_re]
  norm_num [Complex.neg_re,Complex.neg_im] <;> ring

def weakP(x u:ℝ):ℝ:=pTree u+x*pCoefficient u
def weakPair(x u:ℝ):ℝ:=pTree u+2*x*pCoefficient u
def weakCount(x u:ℝ):ℝ:=2*weakP x u+weakPair x u

theorem true_pair_coefficient(u:ℝ):SCoef u (-u)=2*pCoefficient u:=by
  unfold SCoef pCoefficient den
  rw [neg_sq]
  ring

theorem u_tangent : HasDerivAt (fun x:ℝ=>u0+(4*Real.sqrt 3/3)*x) (4*Real.sqrt 3/3) 0:=by
  convert (hasDerivAt_const (0:ℝ) u0).add ((hasDerivAt_id (0:ℝ)).const_mul (4*Real.sqrt 3/3)) using 1
  · rfl
  · ring

def uPath(x:ℝ):ℝ:=u0+(4*Real.sqrt 3/3)*x

theorem den_u0:den u0=1/3:=by unfold den;rw [u0sq];norm_num
theorem pCoefficient_u0:pCoefficient u0=3*Real.sqrt 3:=by unfold pCoefficient;rw [den_u0];unfold u0;ring
theorem tree_p_slope_u0:-4/(1+4*u0^2)= -3:=by rw [u0sq];norm_num

theorem pCoefficient_differentiable(u:ℝ):DifferentiableAt ℝ pCoefficient u:=by
  unfold pCoefficient den
  exact (by fun_prop:DifferentiableAt ℝ (fun x:ℝ=>2*x) u).div (by fun_prop) (by positivity)

theorem count_stationary:HasDerivAt (fun x:ℝ=>weakCount x (uPath x)) 0 0:=by
  have U:HasDerivAt uPath (4*Real.sqrt 3/3) 0:=u_tangent
  have Z:uPath 0=u0:=by simp [uPath]
  have A:HasDerivAt pTree (-3) (uPath 0):=by rw [Z,←tree_p_slope_u0];exact pTree_deriv _ u0pos.ne'
  have C:DifferentiableAt ℝ (fun x:ℝ=>pCoefficient (uPath x)) 0:=(pCoefficient_differentiable _).comp 0 U.differentiableAt
  have F:HasDerivAt (fun x:ℝ=>x*pCoefficient (uPath x)) (3*Real.sqrt 3) 0:=by
    convert (hasDerivAt_id (0:ℝ)).mul C.hasDerivAt using 1
    · rfl
    · simp [Z,pCoefficient_u0]
  have J:HasDerivAt (fun x:ℝ=>3*pTree (uPath x)+4*(x*pCoefficient (uPath x)))
    (3*((-3)*(4*Real.sqrt 3/3))+4*(3*Real.sqrt 3)) 0:=((A.comp 0 U).const_mul 3).add (F.const_mul 4)
  have E:(fun x:ℝ=>weakCount x (uPath x))=(fun x:ℝ=>3*pTree (uPath x)+4*(x*pCoefficient (uPath x))):=by
    funext x;unfold weakCount weakP weakPair;ring
  rw [E]
  convert J using 1 <;>ring

#print axioms momentum_coefficient
#print axioms scatter_coefficient
#print axioms count_stationary
end AdS5CFT4.Perturbative.SL2TreeHexagon
