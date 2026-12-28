import AdS5CFT4.Perturbative.BFKLSpectralPeriods
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
/-! Exact positive Laplace representation of the real cosine-deficit
period, used in a genuine trial function for the BES strong bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open AdS5CFT4.Perturbative.Regge (lap band lap_period)
def cosineDeficit (a x:ℝ):ℝ:=(1-cos (a*x))/x^2
def defPair (a:ℝ)(p:ℝ×ℝ):ℝ:=p.1*lap p.1 a p.2
abbrev positiveVolume:Measure ℝ:=volume.restrict (Ioi 0)

theorem positive_schwinger_second {x:ℝ}(X:0 < x):
    (∫t in Ioi (0:ℝ),t*exp (-t*x))=1/x^2:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=x) (by norm_num) X
  rw [show (2:ℝ)-1=1 by norm_num] at E
  rw [show Real.Gamma (2:ℝ)=1 by simpa using Real.Gamma_nat_eq_factorial 1,Real.rpow_two] at E
  simpa only [Real.rpow_one,mul_comm x,div_pow,one_pow,mul_one,←neg_mul] using E

theorem cosineDeficit_read (a:ℝ){x:ℝ}(X:0 < x):
    (∫t,defPair a (t,x) ∂positiveVolume)=cosineDeficit a x:=by
  change (∫t in Ioi (0:ℝ),t*lap t a x)=_
  have E:(fun t:ℝ=>t*lap t a x)=fun t=>t*exp (-t*x)*(1-cos (a*x)):=by
    funext t;unfold lap;ring
  rw [E,integral_mul_const,positive_schwinger_second X];unfold cosineDeficit;ring

theorem lorentz_period {a:ℝ}(A:0 < a):
    Integrable (fun t:ℝ=>a^2/(t^2+a^2)) positiveVolume ∧
    (∫t,a^2/(t^2+a^2) ∂positiveVolume)=π*a/2:=by
  have E:(fun t:ℝ=>a^2/(t^2+a^2))=fun t=>(1+((1/a)*t)^2)⁻¹:=by
    funext t;field_simp [A.ne',show t^2+a^2≠0 by positivity,show 1+(1/a*t)^2≠0 by positivity];ring
  rw [E]
  refine ⟨(integrable_inv_one_add_mul_sq (one_div_ne_zero A.ne')).integrableOn,?_⟩
  change (∫t in Ioi (0:ℝ),(1+((1/a)*t)^2)⁻¹)=_
  rw [integral_comp_mul_left_Ioi (fun t:ℝ=>(1+t^2)⁻¹) 0 (one_div_pos.mpr A),
    mul_zero,smul_eq_mul,integral_Ioi_inv_one_add_sq,arctan_zero]
  field_simp;ring

theorem defPair_L1 {a:ℝ}(A:0 < a):
    Integrable (defPair a) (positiveVolume.prod positiveVolume):=by
  have C:Continuous (defPair a):=by unfold defPair lap;fun_prop
  apply (integrable_prod_iff C.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact ((lap_period T a).1.const_mul t)
  · apply (lorentz_period A).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have E:(fun x:ℝ=>‖defPair a (t,x)‖)=fun x=>t*lap t a x:=by
      funext x
      change ‖t*lap t a x‖=t*lap t a x
      unfold lap
      rw [Real.norm_of_nonneg (mul_nonneg (show 0≤t from T.le)
        (mul_nonneg (exp_nonneg _) (sub_nonneg.mpr (cos_le_one _)))) ]
    rw [E,integral_const_mul,(lap_period T a).2]
    unfold band
    field_simp [(show 0<t from T).ne',show t^2+a^2≠0 by positivity]

theorem cosineDeficit_period {a:ℝ}(A:0≤a):
    Integrable (cosineDeficit a) positiveVolume ∧
      (∫x,cosineDeficit a x ∂positiveVolume)=π*a/2:=by
  rcases A.eq_or_lt with E|A
  · subst a
    rw [show cosineDeficit 0=fun _=>0 by funext x;simp [cosineDeficit]]
    simp
  have F:=defPair_L1 A
  refine ⟨F.integral_prod_right.congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact cosineDeficit_read a X
  · calc
      _=∫x,∫t,defPair a (t,x) ∂positiveVolume ∂positiveVolume:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
        exact (cosineDeficit_read a X).symm
      _=∫t,∫x,defPair a (t,x) ∂positiveVolume ∂positiveVolume:=
        (integral_integral_swap (f:=fun t x=>defPair a (t,x)) F).symm
      _=∫t,a^2/(t^2+a^2) ∂positiveVolume:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
        change (∫x,t*lap t a x ∂positiveVolume)=_
        rw [integral_const_mul,(lap_period T a).2]
        unfold band;field_simp [(show 0<t from T).ne',show t^2+a^2≠0 by positivity]
      _=_:=(lorentz_period A).2
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.cosineDeficit_period
