import AdS5CFT4.Protected.PenroseAngularLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Exact normalization of both the finite-charge radial law and the
limiting four-dimensional Cartesian Gaussian law. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Real Set MeasureTheory

def primitive(n:ℕ)(u:ℝ):ℝ:=
 -J n^2*((1-u/J n)^(n+2)/(J n+1)-(1-u/J n)^(n+3)/(J n+2))

theorem actual_primitive(n:ℕ)(u:ℝ):
 HasDerivAt (primitive n) (u*(1-u/J n)^(n+1)) u:=by
 have A:HasDerivAt (fun t:ℝ=>1-t/J n) (-1/J n) u:=by
   simpa [div_eq_mul_inv,mul_comm] using ((hasDerivAt_id u).div_const (J n)).const_sub 1
 have B:HasDerivAt (fun t:ℝ=>(1-t/J n)^(n+2)/(J n+1))
   ((n+2:ℕ)*(1-u/J n)^(n+1)*(-1/J n)/(J n+1)) u:=by
   convert (A.pow (n+2)).div_const (J n+1) using 1 <;>simp <;>ring
 have C:HasDerivAt (fun t:ℝ=>(1-t/J n)^(n+3)/(J n+2))
   ((n+3:ℕ)*(1-u/J n)^(n+2)*(-1/J n)/(J n+2)) u:=by
   convert (A.pow (n+3)).div_const (J n+2) using 1 <;>simp <;>ring
 have H:=Jpos n
 have D:HasDerivAt (primitive n) (-J n^2*
     ((n+2:ℕ)*(1-u/J n)^(n+1)*(-1/J n)/(J n+1)-
      (n+3:ℕ)*(1-u/J n)^(n+2)*(-1/J n)/(J n+2))) u:=
   (B.sub C).const_mul (-J n^2)
 have K:((n+2:ℕ):ℝ)=J n+1:=by simp [J];ring
 have L:((n+3:ℕ):ℝ)=J n+2:=by simp [J];ring
 rw [K,L,show n+2=n+1+1 by omega,pow_succ (1-u/J n) (n+1)] at D
 convert D using 1
 generalize (1-u/J n)^(n+1)=A0
 field_simp [H.ne',show J n+1≠0 by positivity,show J n+2≠0 by positivity]
 ring

theorem mass(n:ℕ):∫u,weight n u ∂radMeasure=1:=by
 have E:weight n=(Iic (J n)).indicator (fun u=>coef n*u*(1-u/J n)^(n+1)):=by
   funext u
   by_cases H:u≤J n
   · simp [weight,shape,H]
   · simp [weight,shape,H]
 rw [E,radMeasure,integral_indicator measurableSet_Iic,
   Measure.restrict_restrict (measurableSet_Iic)]
 rw [show Iic (J n) ∩ Ioi 0=Ioc 0 (J n) by ext u; simp [and_comm]]
 rw [←intervalIntegral.integral_of_le (Jpos n).le]
 rw [show (fun u=>coef n*u*(1-u/J n)^(n+1))=
    fun u=>coef n*(u*(1-u/J n)^(n+1)) by funext u;ring,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _=>actual_primitive n u) (by apply Continuous.intervalIntegrable;fun_prop)]
 have H:=Jpos n
 simp [primitive,show J n/J n=1 by exact div_self H.ne',coef]
 field_simp [H.ne'] <;>ring

theorem limit_mass:∫u,limitWeight u ∂radMeasure=1:=by
 unfold limitWeight radMeasure
 change (∫u in Ioi (0:ℝ),u*exp (-u))=1
 rw [show (fun u:ℝ=>u*exp (-u))=fun u=>u^((2:ℝ)-1)*exp (-(1*u)) by
   funext u;norm_num]
 rw [integral_rpow_mul_exp_neg_mul_Ioi (by norm_num :0<(2:ℝ)) (by norm_num :0<(1:ℝ))]
 norm_num [Real.Gamma_nat_eq_factorial]

#print axioms mass
#print axioms limit_mass
end AdS5CFT4.Protected.PenroseSphere
