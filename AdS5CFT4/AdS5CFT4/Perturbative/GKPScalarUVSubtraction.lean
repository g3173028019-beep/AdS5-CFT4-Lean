import AdS5CFT4.Perturbative.GKPScalarVacuumEdge

/-! Genuine L¹ subtraction of the zero-endpoint thermal singularity,
on both energy (negative t) and momentum (positive t) physical
vacuum components. The exponential reference has the same endpoint,
not an additional physical IR damping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

theorem holeWeight_exp_edge{t:ℝ}(T:0<t):|holeWeight t-exp (-t)|≤2*t:=by
  have D:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have P:exp t*exp (-t)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  have L:exp (-t/2)*exp t=exp (t/2):=by rw [←exp_add,show -t/2+t=t/2 by ring]
  have S:exp (-t/2)*exp (t/2)=1:=by rw [←exp_add,show -t/2+t/2=0 by ring,exp_zero]
  have A:exp (-t/2)≤holeWeight t:=by
    unfold holeWeight
    apply (le_div_iff₀ D).mpr
    rw [mul_sub,mul_one,L]
    have J:1-exp (-t)≤t:=by linarith [Real.add_one_le_exp (-t)]
    have K:=mul_le_mul_of_nonneg_left J (exp_pos (t/2)).le
    rw [mul_sub,mul_one,←exp_add,show t/2+ -t= -t/2 by ring] at K
    linarith
  have B:holeWeight t≤1+t:=by
    have K:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (exp_pos (-t/2)).le
    rw [←exp_add,show t+ -t/2=t/2 by ring] at K
    have U:holeWeight t≤(1+t)*exp (-t/2):=by
      unfold holeWeight
      apply (div_le_iff₀ D).mpr
      rw [mul_sub,mul_one,mul_assoc, L]
      linarith
    exact U.trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith)))
  have C:exp (-t)≤holeWeight t:=(exp_le_exp.mpr (by linarith)).trans A
  rw [abs_of_nonneg (sub_nonneg.mpr C)]
  linarith [Real.add_one_le_exp (-t)]

theorem thermal_subtract_bound{t:ℝ}(T:0<t):
    |(holeWeight t-exp (-t))/t|≤(2*exp (1/4)+5)*exp (-t/4):=by
  rw [abs_div,abs_of_pos T]
  by_cases H:t≤1
  · have B:=holeWeight_exp_edge T
    have A:1≤exp (1/4)*exp (-t/4):=by rw [←exp_add];exact one_le_exp_iff.mpr (by linarith)
    apply (div_le_iff₀ T).mpr
    calc
      _≤2*t:=B
      _≤(2*exp (1/4)*exp (-t/4))*t:=by nlinarith [mul_le_mul_of_nonneg_right A T.le]
      _≤_:=by nlinarith [exp_pos (-t/4),mul_nonneg (exp_pos (-t/4)).le T.le]
  · have Q:|holeWeight t-exp (-t)|≤5*exp (-t/4):=by
      have A:=abs_sub (holeWeight t) (exp (-t))
      rw [abs_of_nonneg (holeWeight_nonneg T),abs_of_pos (exp_pos _)] at A
      have B:exp (-t)≤exp (-t/4):=exp_le_exp.mpr (by linarith)
      linarith [holeWeight_bound T]
    calc
      _≤(5*exp (-t/4))/t:=div_le_div_of_nonneg_right Q T.le
      _≤5*exp (-t/4):=div_le_self (by positivity) (not_le.mp H).le
      _≤_:=by nlinarith [mul_nonneg (exp_pos (1/4)).le (exp_pos (-t/4)).le]

def uvRemainder(g:ℝ)(minus:Bool)(t:ℝ):ℝ:=
  (physicalQuotient g (if minus then -t else t)*holeWeight t-
      physicalQuotient g 0*exp (-t))/t

theorem uvRemainder_L1(g:ℝ)(minus:Bool):IntegrableOn (uvRemainder g minus) (Ioi (0:ℝ)):=by
  let C:ℝ:=4*zeroVacuumCap g+|physicalQuotient g 0| *(2*exp (1/4)+5)
  have cap:0≤zeroVacuumCap g:=abs_nonneg _ |>.trans (by
    have H:=true_vacuum_edge g 1
    rwa [abs_one,mul_one] at H)
  apply ((integrableOn_exp_mul_Ioi (a:=(-1/4:ℝ)) (by norm_num) 0).const_mul C).mono'
  · unfold uvRemainder
    cases minus <;>simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact (((physicalQuotient g).continuous.measurable.mul
        (show Measurable holeWeight by unfold holeWeight;fun_prop)).sub
        (show Measurable (fun t:ℝ=>physicalQuotient g 0*exp (-t)) by fun_prop)).div measurable_id |>.aestronglyMeasurable
    · exact ((((physicalQuotient g).continuous.measurable.comp measurable_neg).mul
        (show Measurable holeWeight by unfold holeWeight;fun_prop)).sub
        (show Measurable (fun t:ℝ=>physicalQuotient g 0*exp (-t)) by fun_prop)).div measurable_id |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    change 0<t at T
    let x:ℝ:=if minus then -t else t
    have X:|x|=t:=by cases minus <;>simp [x,abs_of_pos T]
    have A:|physicalQuotient g x-physicalQuotient g 0|≤zeroVacuumCap g*t:=by
      simpa only [X] using true_vacuum_edge g x
    rw [Real.norm_eq_abs]
    change |(physicalQuotient g x*holeWeight t-physicalQuotient g 0*exp (-t))/t|≤_
    rw [show (physicalQuotient g x*holeWeight t-physicalQuotient g 0*exp (-t))/t=
      ((physicalQuotient g x-physicalQuotient g 0)/t)*holeWeight t+
      physicalQuotient g 0*((holeWeight t-exp (-t))/t) by ring]
    calc
      _≤|((physicalQuotient g x-physicalQuotient g 0)/t)*holeWeight t|+
          |physicalQuotient g 0*((holeWeight t-exp (-t))/t)|:=abs_add_le _ _
      _≤zeroVacuumCap g*(4*exp (-t/4))+
        |physicalQuotient g 0| *((2*exp (1/4)+5)*exp (-t/4)):=by
        rw [abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T),abs_div,abs_of_pos T]
        have U:|physicalQuotient g x-physicalQuotient g 0|/t≤zeroVacuumCap g:=(div_le_iff₀ T).mpr A
        exact add_le_add
          (mul_le_mul U (holeWeight_bound T) (holeWeight_nonneg T) cap)
          (mul_le_mul_of_nonneg_left (thermal_subtract_bound T) (abs_nonneg _))
      _=_:=by unfold C;rw [show -t/4=(-1/4)*t by ring];ring

#print axioms uvRemainder_L1
end AdS5CFT4.Perturbative.BES.Cusp
