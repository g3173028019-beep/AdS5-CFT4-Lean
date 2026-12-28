import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Exact measured Abel composition kernel. The two endpoint
square-root singularities are integrable and yield π, for every
strictly positive interval length. This is the real beta integral,
independently tied to the Mathlib Gamma normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Set
open scoped Topology
def unitKernel(u:ℝ):ℝ:=1/sqrt u*(1/sqrt (1-u))
def pairKernel(a b r:ℝ):ℝ:=1/sqrt (b-r)*(1/sqrt (r-a))

theorem unit_cast:
    (((∫u in Ioo (0:ℝ) 1,unitKernel u):ℝ):ℂ)=Complex.betaIntegral (1/2) (1/2):=by
  have E:(∫u in Ioo (0:ℝ) 1,(unitKernel u:ℂ))=Complex.ofReal (∫u in Ioo (0:ℝ) 1,unitKernel u):=integral_ofReal
  rw [←E,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  unfold unitKernel
  dsimp only
  rw [one_div,one_div,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ←Real.rpow_neg hu.1.le,←Real.rpow_neg (sub_nonneg.mpr hu.2.le),
    Complex.ofReal_mul,Complex.ofReal_cpow hu.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
  push_cast
  norm_num

theorem unit_integral:(∫u in Ioo (0:ℝ) 1,unitKernel u)=π:=by
  have E:=unit_cast
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)] at E
  have S:(1/2:ℂ)+(1/2:ℂ)=1:=by ring
  rw [S,Complex.Gamma_one,div_one] at E
  have G:Complex.Gamma (1/2:ℂ)=(sqrt π:ℂ):=by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.Gamma_ofReal,Real.Gamma_one_half_eq]
  rw [G,←Complex.ofReal_mul,←sq,sq_sqrt pi_pos.le] at E
  exact Complex.ofReal_inj.mp E

theorem actual_pair_integral {a b:ℝ}(hab:a<b):
    (∫r in Ioo a b,pairKernel a b r)=π:=by
  have D:0<b-a:=sub_pos.mpr hab
  have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun r:ℝ=>(r-a)/(b-a)) (f':=fun _=>1/(b-a)) (g:=unitKernel) (a:=a) (b:=b)
    (by fun_prop) (fun r _=>by simpa using ((hasDerivAt_id' r).sub_const a).div_const (b-a))
    (fun r _=>by positivity)
  simp only [sub_self,zero_div,div_self D.ne'] at E
  rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at E
  have Q:(∫r in Ioo a b,(unitKernel ∘ fun r=> (r-a)/(b-a)) r*(1/(b-a)))=
      ∫r in Ioo a b,pairKernel a b r:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have U:0<r-a:=sub_pos.mpr hr.1
    have V:0<b-r:=sub_pos.mpr hr.2
    have EE:1-(r-a)/(b-a)=(b-r)/(b-a):=by field_simp [D.ne'];ring
    unfold unitKernel pairKernel
    simp only [Function.comp_apply]
    rw [EE,sqrt_div U.le,sqrt_div V.le]
    field_simp [D.ne',(sqrt_pos.mpr U).ne',(sqrt_pos.mpr V).ne',(sqrt_pos.mpr D).ne']
    rw [sq_sqrt D.le]
  rw [Q,unit_integral] at E
  exact E

theorem actual_pair_integrable {a b:ℝ}(hab:a<b):IntegrableOn (pairKernel a b) (Ioo a b):=by
  by_contra H
  have A:=actual_pair_integral hab
  rw [integral_undef H] at A
  exact pi_ne_zero A.symm

#print axioms unit_integral
#print axioms actual_pair_integral
#print axioms actual_pair_integrable
end AdS5CFT4.Gauge.StripTomography
