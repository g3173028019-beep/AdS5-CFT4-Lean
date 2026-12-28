import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
/-! # True second and fourth jets of the ellipsoid spectral numerators
The exact denominator need not be expanded to fourth order.
The relevant real squashing numerator cosh(k sinh s)−1
has measured derivative jets (0,0,k²,0,4k²+k⁴);
the real mass numerator 1−cos(k m) has
(0,0,k²,0,−k⁴). Calculate actual derivatives at zero,
not just a formal cancellation of power series.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidMassJet

def A(k s:ℝ):ℝ:=cosh (k*sinh s)-1
def M(k m:ℝ):ℝ:=1-cos (k*m)
def R(s:ℝ):ℝ:=sinh s^2

theorem A_smooth(k:ℝ)(n:ℕ):ContDiff ℝ n (A k):=by unfold A;fun_prop
theorem M_smooth(k:ℝ)(n:ℕ):ContDiff ℝ n (M k):=by unfold M;fun_prop
theorem R_smooth(n:ℕ):ContDiff ℝ n R:=by unfold R;fun_prop

def A1(k s:ℝ):ℝ:=k*cosh s*sinh (k*sinh s)
def A2(k s:ℝ):ℝ:=k*sinh s*sinh (k*sinh s)+k^2*cosh s^2*cosh (k*sinh s)
def A3(k s:ℝ):ℝ:=k*cosh s*sinh (k*sinh s)+3*k^2*sinh s*cosh s*cosh (k*sinh s)+
  k^3*cosh s^3*sinh (k*sinh s)

theorem dsinh(k s:ℝ):HasDerivAt (fun x ↦sinh (k*sinh x)) (k*cosh s*cosh (k*sinh s)) s:=by
  have H:=((hasDerivAt_sinh (k*sinh s)).comp s ((hasDerivAt_sinh s).const_mul k))
  rw [show cosh (k*sinh s)*(k*cosh s)=k*cosh s*cosh (k*sinh s) by ring] at H
  exact H
theorem dcosh(k s:ℝ):HasDerivAt (fun x ↦cosh (k*sinh x)) (k*cosh s*sinh (k*sinh s)) s:=by
  have H:=((hasDerivAt_cosh (k*sinh s)).comp s ((hasDerivAt_sinh s).const_mul k))
  rw [show sinh (k*sinh s)*(k*cosh s)=k*cosh s*sinh (k*sinh s) by ring] at H
  exact H

theorem deriv_A(k:ℝ):deriv (A k)=A1 k:=by
  funext s
  exact ((dcosh k s).sub_const 1).deriv

theorem deriv_A1(k:ℝ):deriv (A1 k)=A2 k:=by
  funext s
  have H:=((hasDerivAt_cosh s).const_mul k).mul (dsinh k s)
  change HasDerivAt (A1 k) _ s at H
  rw [H.deriv]
  unfold A2
  ring

theorem deriv_A2(k:ℝ):deriv (A2 k)=A3 k:=by
  funext s
  have H:=(((hasDerivAt_sinh s).const_mul k).mul (dsinh k s)).add
    ((((hasDerivAt_cosh s).pow 2).const_mul (k^2)).mul (dcosh k s))
  change HasDerivAt (A2 k) _ s at H
  rw [H.deriv]
  unfold A3
  simp only [Pi.pow_apply]
  ring

theorem deriv_A3_zero(k:ℝ):deriv (A3 k) 0=4*k^2+k^4:=by
  have H:=((((hasDerivAt_cosh (0:ℝ)).const_mul k).mul (dsinh k 0)).add
    (((((hasDerivAt_sinh (0:ℝ)).const_mul (3*k^2)).mul (hasDerivAt_cosh (0:ℝ)))).mul (dcosh k 0))).add
    ((((hasDerivAt_cosh (0:ℝ)).pow 3).const_mul (k^3)).mul (dsinh k 0))
  change HasDerivAt (A3 k) _ 0 at H
  rw [H.deriv]
  simp
  ring

theorem A0(k:ℝ):A k 0=0:=by simp [A]
theorem A_first(k:ℝ):iteratedDeriv 1 (A k) 0=0:=by rw [iteratedDeriv_one,deriv_A];simp [A1]
theorem A_second(k:ℝ):iteratedDeriv 2 (A k) 0=k^2:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,deriv_A,deriv_A1]
  simp [A2]
theorem A_third(k:ℝ):iteratedDeriv 3 (A k) 0=0:=by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,
    iteratedDeriv_one,deriv_A,deriv_A1,deriv_A2]
  simp [A3]
theorem A_fourth(k:ℝ):iteratedDeriv 4 (A k) 0=4*k^2+k^4:=by
  rw [iteratedDeriv_succ (n:=3),iteratedDeriv_succ (n:=2),
    iteratedDeriv_succ (n:=1),iteratedDeriv_one,deriv_A,deriv_A1,deriv_A2,deriv_A3_zero]

theorem M0(k:ℝ):M k 0=0:=by simp [M]
theorem M_second(k:ℝ):iteratedDeriv 2 (M k) 0=k^2:=by
  unfold M
  rw [iteratedDeriv_const_sub (by decide :0<2) 1,iteratedDeriv_neg,
    iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ 2 cos)]
  norm_num [show (2:ℕ)=2*1 by decide,Real.iteratedDeriv_even_cos]
theorem M_fourth(k:ℝ):iteratedDeriv 4 (M k) 0= -k^4:=by
  unfold M
  rw [iteratedDeriv_const_sub (by decide :0<4) 1,iteratedDeriv_neg,
    iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ 4 cos)]
  norm_num [show (4:ℕ)=2*2 by decide,Real.iteratedDeriv_even_cos]

theorem R_eq:R=fun s ↦(cosh (2*s)-1)/2:=by
  funext s
  unfold R
  rw [cosh_two_mul]
  linear_combination -(Real.cosh_sq_sub_sinh_sq s)/2

theorem R_second:iteratedDeriv 2 R 0=2:=by
  rw [R_eq,iteratedDeriv_div_const]
  have E:(fun s:ℝ ↦cosh (2*s)-1)=(fun s ↦(-1:ℝ)+cosh (2*s)):=by funext s;ring
  rw [E,iteratedDeriv_const_add (by decide :0<2) (-1),
    iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ 2 cosh)]
  norm_num [show (2:ℕ)=2*1 by decide,Real.iteratedDeriv_even_cosh]
theorem R_fourth:iteratedDeriv 4 R 0=8:=by
  rw [R_eq,iteratedDeriv_div_const]
  have E:(fun s:ℝ ↦cosh (2*s)-1)=(fun s ↦(-1:ℝ)+cosh (2*s)):=by funext s;ring
  rw [E,iteratedDeriv_const_add (by decide :0<4) (-1),
    iteratedDeriv_comp_const_mul (by fun_prop : ContDiff ℝ 4 cosh)]
  norm_num [show (4:ℕ)=2*2 by decide,Real.iteratedDeriv_even_cosh]

#print axioms A_fourth
#print axioms M_fourth
#print axioms R_fourth
end AdS5CFT4.Localization.EllipsoidMassJet
