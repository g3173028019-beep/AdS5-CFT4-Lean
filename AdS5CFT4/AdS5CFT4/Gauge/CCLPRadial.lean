import AdS5CFT4.SUSY.IndexHorizon
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Minimal 5d gauged supergravity charged rotating solution of Chong,
Cvetić, Lü and Pope, hep-th/0506029v1, in unit AdS radius g=1.
We retain two independent rotations, with |a|,|b|<1 and select the
positive area BH branch. The original metric and consistent truncation
are established physical inputs, not a claim to re-solve all EOM. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real
abbrev xi:=AdS5CFT4.SUSY.IndexHorizon.Xi
abbrev charge:=AdS5CFT4.SUSY.IndexHorizon.q0
abbrev mass:=AdS5CFT4.SUSY.IndexHorizon.m0
abbrev h:=AdS5CFT4.SUSY.IndexHorizon.rad2
def deltaR(a b m q r:ℝ):ℝ:=AdS5CFT4.SUSY.IndexHorizon.radial a b q m (r^2)/r^2
theorem xi_pos {a:ℝ}(lo:-1<a)(hi:a<1):0<xi a:=by unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;nlinarith [mul_pos (show 0<1+a by linarith) (show 0<1-a by linarith)]
theorem h_implies_sum_pos {a b:ℝ}(al:-1<a)(au:a<1)(bl:-1<b)(bu:b<1)(hp:0<h a b):0<a+b:=by
  unfold h AdS5CFT4.SUSY.IndexHorizon.rad2 at hp
  by_contra hc
  have H:a+b≤0:=le_of_not_gt hc
  by_cases A:0≤a
  · have B:b≤0:=by linarith
    have E:a*b≤0:=mul_nonpos_of_nonneg_of_nonpos A B
    linarith
  · have aN:a<0:=lt_of_not_ge A
    by_cases B:0≤b
    · have E:a*b≤0:=mul_nonpos_of_nonpos_of_nonneg aN.le B
      linarith
    · have bN:b<0:=lt_of_not_ge B
      have E:a*(1+b)<0:=mul_neg_of_neg_of_pos aN (by linarith)
      nlinarith
theorem actual_delta_factor(a b r:ℝ):
    deltaR a b (mass a b) (charge a b) r=(r^2-h a b)^2*(r^2+(1+a+b)^2)/r^2:=by
  unfold deltaR
  rw [AdS5CFT4.SUSY.IndexHorizon.double_root]
theorem largest_horizon {a b r:ℝ}(hp:0<h a b)(rp:0<r):
    deltaR a b (mass a b) (charge a b) r=0 ↔ r=sqrt (h a b):=by
  rw [actual_delta_factor]
  have P:0<r^2+(1+a+b)^2:=by positivity
  have E:(r^2-h a b)^2=0 ↔ r=sqrt (h a b):=by
    constructor
    · intro H
      have H1:r^2=h a b:=by nlinarith
      rw [←H1,sqrt_sq rp.le]
    · rintro rfl
      rw [sq_sqrt hp.le,sub_self,zero_pow (by decide)]
  rw [←E]
  simp [P.ne',rp.ne']
theorem exterior_lapse_positive {a b r:ℝ}(hp:0<h a b)(rp:sqrt (h a b)<r):
    0<deltaR a b (mass a b) (charge a b) r:=by
  rw [actual_delta_factor]
  have R:0<r:=(sqrt_pos.mpr hp).trans rp
  have H:0<r^2-h a b:=by nlinarith [sq_sqrt hp.le,mul_pos (sub_pos.mpr rp) (show 0<r+sqrt (h a b) by positivity)]
  positivity
def areaDenom(a b q x:ℝ):ℝ:=(x+a^2)*(x+b^2)+a*b*q
def omegaA(a b q x:ℝ):ℝ:=(a*(x+b^2)*(1+x)+b*q)/areaDenom a b q x
def omegaB(a b q x:ℝ):ℝ:=omegaA b a q x
abbrev tempNum:=AdS5CFT4.SUSY.IndexHorizon.tempNum
theorem physical_area_denominator(a b:ℝ):
    areaDenom a b (charge a b) (h a b)=(a+b)*h a b*(1+a)*(1+b):=by unfold areaDenom charge h AdS5CFT4.SUSY.IndexHorizon.q0 AdS5CFT4.SUSY.IndexHorizon.rad2;ring
theorem physical_horizon_thermo {a b:ℝ}(al:-1<a)(au:a<1)(bl:-1<b)(bu:b<1)(hp:0<h a b):
    0<areaDenom a b (charge a b) (h a b)∧
    omegaA a b (charge a b) (h a b)=1∧
    omegaB a b (charge a b) (h a b)=1∧
    tempNum a b (charge a b) (h a b)=0:=by
  have AB:=h_implies_sum_pos al au bl bu hp
  have D:0<areaDenom a b (charge a b) (h a b):=by rw [physical_area_denominator];exact mul_pos (mul_pos (mul_pos AB hp) (by linarith)) (by linarith)
  have DA:a*(h a b+b^2)*(1+h a b)+b*charge a b=areaDenom a b (charge a b) (h a b):=by unfold areaDenom h charge AdS5CFT4.SUSY.IndexHorizon.q0 AdS5CFT4.SUSY.IndexHorizon.rad2;ring
  have DB:b*(h a b+a^2)*(1+h a b)+a*charge a b=areaDenom b a (charge a b) (h a b):=by unfold areaDenom h charge AdS5CFT4.SUSY.IndexHorizon.q0 AdS5CFT4.SUSY.IndexHorizon.rad2;ring
  have S:areaDenom b a (charge a b) (h a b)=areaDenom a b (charge a b) (h a b):=by unfold areaDenom;ring
  refine ⟨D,?_,?_,?_⟩
  · rw [omegaA,DA,div_self D.ne']
  · rw [omegaB,omegaA,DB,S,div_self D.ne']
  · exact AdS5CFT4.SUSY.IndexHorizon.extremal a b
theorem double_root_actual_derivative {a b:ℝ}(hp:0<h a b):
    HasDerivAt (deltaR a b (mass a b) (charge a b)) 0 (sqrt (h a b)):=by
  let r:=sqrt (h a b)
  have R:0<r:=sqrt_pos.mpr hp
  have A: r^2=h a b:=sq_sqrt hp.le
  have P:HasDerivAt (fun x:ℝ=>(x^2-h a b)^2) 0 r:=by
    convert ((hasDerivAt_pow 2 r).sub_const (h a b)).fun_pow 2 using 1
    simp [A]
  have Q:HasDerivAt (fun x:ℝ=>(x^2+(1+a+b)^2)/x^2) (deriv (fun x:ℝ=>(x^2+(1+a+b)^2)/x^2) r) r:=by
    apply DifferentiableAt.hasDerivAt
    fun_prop (disch:=positivity)
  convert (P.fun_mul Q) using 1
  · ext x
    rw [actual_delta_factor]
    ring
  · simp [A]
#print axioms largest_horizon
#print axioms physical_horizon_thermo
#print axioms double_root_actual_derivative
end AdS5CFT4.Gauge.CCLP
