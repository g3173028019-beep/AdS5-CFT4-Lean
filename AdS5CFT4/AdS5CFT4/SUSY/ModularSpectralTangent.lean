import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # True modular elliptic points of the N=4 conformal manifold
Coupling τ=θ/(2π)+4πi/gYM². The integer modular maps S and
ST⁻¹ are literally −1/τ and −1/(τ−1). Derive their real
tangents from the genuine complex derivative. No assumption
of a differentiable nonprotected operator branch here. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex
open scoped Topology

def mob (c:ℝ)(z:ℂ):ℂ:=-(z+(c:ℂ))⁻¹
def slope (c:ℝ)(z:ℂ):ℂ:=((z+(c:ℂ))^2)⁻¹
def tangent (c:ℝ)(z:ℂ):ℂ→L[ℝ]ℂ:=ContinuousLinearMap.mul ℝ ℂ (slope c z)

lemma denominator_ne {c:ℝ}{z:ℂ}(H:0<z.im):z+(c:ℂ)≠0:=by
  intro E
  have J:=congrArg Complex.im E
  simp at J
  linarith

theorem actual_complex_jet {c:ℝ}{z:ℂ}(H:z+(c:ℂ)≠0):
    HasDerivAt (mob c) (slope c z) z:=by
  have D:HasDerivAt (fun w:ℂ=>w+(c:ℂ)) 1 z:=(hasDerivAt_id z).add_const _
  have E:HasDerivAt (fun w:ℂ=>(w+(c:ℂ))⁻¹) (-1/(z+(c:ℂ))^2) z:=D.inv H
  change HasDerivAt (fun w:ℂ=>-(w+(c:ℂ))⁻¹) (slope c z) z
  have Q:HasDerivAt (fun w:ℂ=>-(w+(c:ℂ))⁻¹) (-(-1/(z+(c:ℂ))^2)) z:=HasDerivAt.neg E
  convert Q using 1
  simp [slope,div_eq_mul_inv]

theorem actual_real_jet {c:ℝ}{z:ℂ}(H:z+(c:ℂ)≠0):
    HasFDerivAt (fun z:ℂ=>mob c z) (tangent c z) z:=by
  convert (actual_complex_jet H).hasFDerivAt.restrictScalars ℝ using 1
  ext v
  change slope c z*v=v*slope c z
  ring

theorem tangent_apply (c:ℝ)(z v:ℂ):tangent c z v=slope c z*v:=rfl

def rho:ℂ:=(1+(Real.sqrt 3:ℝ)*Complex.I)/2

lemma rho_re:rho.re=1/2:=by norm_num [rho,Complex.div_re,Complex.mul_re]
lemma rho_im:rho.im=Real.sqrt 3/2:=by simp [rho,Complex.div_im,Complex.mul_im]

lemma rho_upper:0<rho.im:=by rw [rho_im]; positivity

lemma rho_poly:rho^2-rho+1=0:=by
  apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im,rho_re,rho_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]

theorem S_fixed:mob 0 Complex.I=Complex.I:=by
  unfold mob
  push_cast
  simp only [add_zero]
  rw [Complex.inv_I,neg_neg]

theorem S_slope:slope 0 Complex.I=(-1:ℂ):=by simp [slope,Complex.I_sq]

theorem STinv_fixed:mob (-1) rho=rho:=by
  have Z:rho-1≠0:=by simpa [sub_eq_add_neg] using denominator_ne (c:=-1) rho_upper
  have E:rho*(rho-1)= -1:=by linear_combination rho_poly
  have H:-(rho-1)⁻¹=rho:=by
    rw [←neg_one_mul,←div_eq_mul_inv]
    apply (div_eq_iff Z).2
    exact E.symm
  simpa [mob,sub_eq_add_neg] using H

theorem STinv_slope:slope (-1) rho= -star rho:=by
  have Z:rho-1≠0:=by simpa [sub_eq_add_neg] using denominator_ne (c:=-1) rho_upper
  have R:(rho-1)^2=-rho:=by linear_combination rho_poly
  have N:rho*star rho=1:=by
    apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,rho_re,rho_im,Complex.star_def] <;>
      nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
  have Q:rho≠0:=by intro H;rw [H,zero_mul] at N;norm_num at N
  change ((rho-1)^2)⁻¹= -star rho
  rw [R,inv_neg]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  exact N

#print axioms actual_real_jet
#print axioms STinv_slope
end AdS5CFT4.SUSY.ModularSpectrum
