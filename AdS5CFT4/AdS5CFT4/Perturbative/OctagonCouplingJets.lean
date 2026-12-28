import AdS5CFT4.Perturbative.OctagonSudakovCoefficients
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Expansion coefficients of the octagon coupling function. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real
open AdS5CFT4.Perturbative.BES (zeta)

def lc(x:ℝ):ℝ:=log (cosh x)
def tc(x:ℝ):ℝ:=sinh x/cosh x

theorem tc_jet(x:ℝ):HasDerivAt tc (1-tc x^2) x:=by
  have H:HasDerivAt tc ((cosh x*cosh x-sinh x*sinh x)/(cosh x)^2) x:=
    (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  convert H using 1
  unfold tc
  field_simp [(cosh_pos x).ne']

theorem lc_jet(x:ℝ):HasDerivAt lc (tc x) x:=by
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

def L2(x:ℝ):ℝ:=1-tc x^2
def L3(x:ℝ):ℝ:= -2*tc x+2*tc x^3
def L4(x:ℝ):ℝ:= -2+8*tc x^2-6*tc x^4
def L5(x:ℝ):ℝ:=16*tc x-40*tc x^3+24*tc x^5
def L6(x:ℝ):ℝ:=16-136*tc x^2+240*tc x^4-120*tc x^6

theorem L2_jet(x:ℝ):HasDerivAt L2 (L3 x) x:=by
  have H:=((tc_jet x).pow 2).const_sub 1
  convert H using 1
  · rfl
  · unfold L3;ring

theorem L3_jet(x:ℝ):HasDerivAt L3 (L4 x) x:=by
  have H:=((tc_jet x).const_mul (-2)).add (((tc_jet x).pow 3).const_mul 2)
  convert H using 1
  · rfl
  · unfold L4;ring

theorem L4_jet(x:ℝ):HasDerivAt L4 (L5 x) x:=by
  have H:=((((tc_jet x).pow 2).const_mul 8).const_add (-2)).sub (((tc_jet x).pow 4).const_mul 6)
  convert H using 1
  · rfl
  · unfold L5;ring

theorem L5_jet(x:ℝ):HasDerivAt L5 (L6 x) x:=by
  have H:=(((tc_jet x).const_mul 16).sub (((tc_jet x).pow 3).const_mul 40)).add
    (((tc_jet x).pow 5).const_mul 24)
  convert H using 1
  · rfl
  · unfold L6;ring

theorem lc_deriv1:iteratedDeriv 1 lc=tc:=by
  rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
  funext x;exact (lc_jet x).deriv

theorem lc_deriv2:iteratedDeriv 2 lc=L2:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,lc_deriv1]
  funext x;exact (tc_jet x).deriv

theorem lc_deriv3:iteratedDeriv 3 lc=L3:=by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,lc_deriv2]
  funext x;exact (L2_jet x).deriv

theorem lc_deriv4:iteratedDeriv 4 lc=L4:=by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,lc_deriv3]
  funext x;exact (L3_jet x).deriv

theorem lc_deriv5:iteratedDeriv 5 lc=L5:=by
  rw [show (5:ℕ)=4+1 by decide,iteratedDeriv_succ,lc_deriv4]
  funext x;exact (L4_jet x).deriv

theorem lc_deriv6:iteratedDeriv 6 lc=L6:=by
  rw [show (6:ℕ)=5+1 by decide,iteratedDeriv_succ,lc_deriv5]
  funext x;exact (L5_jet x).deriv

def gammaOct(g:ℝ):ℝ:=2/π^2*lc (2*π*g)
def gammaTaylor(n:ℕ):ℝ:=iteratedDeriv n gammaOct 0/(n.factorial:ℝ)

theorem lc_smooth(n:ℕ):ContDiff ℝ n lc:=by
  unfold lc
  exact contDiff_cosh.log (fun x=>(cosh_pos x).ne')

theorem gammaTaylor_eq(n:ℕ):
    gammaTaylor n=(2/π^2)*(2*π)^n*iteratedDeriv n lc 0/(n.factorial:ℝ):=by
  unfold gammaTaylor gammaOct
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul (lc_smooth n)]
  simp only [Pi.mul_apply,mul_zero]
  ring

theorem gammaTaylor_values:
    gammaTaylor 0=0 ∧ gammaTaylor 1=0 ∧ gammaTaylor 2=4 ∧
      gammaTaylor 3=0 ∧ gammaTaylor 4= -16*zeta 2 ∧ gammaTaylor 5=0 ∧
      gammaTaylor 6=256*zeta 4:=by
  simp only [gammaTaylor_eq,lc_deriv1,lc_deriv2,lc_deriv3,lc_deriv4,lc_deriv5,lc_deriv6,
    iteratedDeriv_zero,L2,L3,L4,L5,L6,tc,lc,sinh_zero,cosh_zero,log_one,div_one,
    zeta2val,zeta4val]
  norm_num [Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  <;> simp <;>ring
  all_goals simp

theorem gammaOct_nonneg(g:ℝ):0≤gammaOct g:=by
  unfold gammaOct lc
  exact mul_nonneg (by positivity) (log_nonneg (one_le_cosh _))

#print axioms gammaTaylor_values
#print axioms gammaOct_nonneg
end AdS5CFT4.Perturbative.Octagon
