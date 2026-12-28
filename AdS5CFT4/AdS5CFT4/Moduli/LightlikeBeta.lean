import AdS5CFT4.Localization.VacuumStripMath
/-! General quartic optical depth. The old vacuum strip used moment t²;
the thermal lightlike Wilson sheet needs the *zeroth* moment. A single
positive-index Mellin/Beta change of variables covers both, but not the
redshift or tensor normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Real Set Filter MeasureTheory
open scoped Topology
def quarticMoment(a:ℝ):ℝ:=∫ t in Ioo (0:ℝ) 1, t^(4*a-1)/sqrt (1-t^4)
def betaDensity(a u:ℝ):ℝ:=u^(a-1)*(1-u)^(-(1/2:ℝ))
theorem beta_change (a:ℝ):
    4*quarticMoment a=∫u in Ioo (0:ℝ) 1,betaDensity a u:=by
  have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun t:ℝ=>t^4) (f':=fun t=>4*t^3) (g:=betaDensity a) (a:=0) (b:=1)
    (by fun_prop) (fun t _=>by simpa using (hasDerivAt_id' t).fun_pow 4)
    (fun t ht=>by
      have h:0<t:=by simpa using ht.1
      positivity)
  simp only [zero_pow (by decide:4≠0),one_pow] at E
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at E
  have pt:(∫t in Ioo (0:ℝ) 1,(betaDensity a ∘ fun t:ℝ=>t^4) t*(4*t^3))=
      ∫t in Ioo (0:ℝ) 1,4*(t^(4*a-1)/sqrt (1-t^4)):=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    have tr:=AdS5CFT4.Localization.VacuumStripMath.turnPositive ht
    have pp:t^((4:ℝ)*(a-1))*t^3=t^(4*a-1):=by
      rw [←Real.rpow_natCast t 3,←Real.rpow_add ht.1];congr 1;norm_num;ring
    dsimp [betaDensity];rw [←Real.rpow_natCast_mul ht.1.le,Real.rpow_neg tr.le,←Real.sqrt_eq_rpow]
    norm_num1;field_simp [(sqrt_pos.mpr tr).ne'];linear_combination pp
  rw [pt,integral_const_mul] at E;exact E
theorem quartic_gamma {a:ℝ}(ha:0<a):
    4*quarticMoment a=Gamma a*sqrt Real.pi/Gamma (a+1/2):=by
  have ec:((4*quarticMoment a:ℝ):ℂ)=Complex.betaIntegral (a:ℂ) ((1/2:ℝ):ℂ):=by
    have e1:(∫t in Ioo (0:ℝ) 1,(betaDensity a t:ℂ))=Complex.ofReal (∫t in Ioo (0:ℝ) 1,betaDensity a t):=integral_ofReal
    rw [beta_change,←e1];unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    dsimp [betaDensity]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast;norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by norm_num),←Complex.ofReal_add,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,←Complex.ofReal_mul,←Complex.ofReal_div] at ec
  have result : 4*quarticMoment a=Gamma a*Gamma (1/2)/Gamma (a+1/2):=Complex.ofReal_injective ec
  rw [Gamma_one_half_eq] at result;exact result
def opticalI:ℝ:=∫ t in Ioo (0:ℝ) 1,1/sqrt (1-t^4)
theorem optical_gamma:opticalI=sqrt Real.pi*Gamma (5/4)/Gamma (3/4):=by
  have e:=quartic_gamma (a:=1/4) (by norm_num)
  have m:quarticMoment (1/4)=opticalI:=by norm_num [quarticMoment,opticalI]
  have u:Gamma (5/4)=(1/4)*Gamma (1/4):=by rw [show (5/4:ℝ)=1/4+1 by norm_num,Gamma_add_one (by norm_num)]
  rw [m,show (1/4+1/2:ℝ)=3/4 by norm_num] at e;rw [u];linear_combination e/4
theorem optical_pos:0<opticalI:=by rw [optical_gamma];positivity [Gamma_pos_of_pos (by norm_num:0<(5/4:ℝ)),Gamma_pos_of_pos (by norm_num:0<(3/4:ℝ))]
theorem opt_integrable:IntegrableOn (fun t:ℝ=>1/sqrt (1-t^4)) (Ioo (0:ℝ) 1):=by
  by_contra hn
  have zero:opticalI=0:=integral_undef hn
  linarith [optical_pos]
#print axioms quartic_gamma
#print axioms optical_gamma
end AdS5CFT4.Moduli.Lightlike
