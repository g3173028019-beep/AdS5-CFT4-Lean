import AdS5CFT4.Perturbative.BESVacuumParitySystem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual nonprotected scalar-hole rapidity kernel of Basso Eq.4.6.
The original thermal denominator is preserved; removing only the
constant energy baseline makes all rapidity-dependent integrals L¹
for the bounded physical finite-g BES functions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

def holeWeight(t:ℝ):ℝ:=t*exp (t/2)/(exp t-1)

theorem holeWeight_nonneg{t:ℝ}(T:0<t):0≤holeWeight t:=by
  unfold holeWeight
  exact div_nonneg (by positivity) (sub_nonneg.mpr (one_lt_exp_iff.mpr T).le)

theorem holeWeight_bound{t:ℝ}(T:0<t):holeWeight t≤4*exp (-t/4):=by
  have E:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have A:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (exp_pos (-t/2)).le
  rw [←exp_add,show t+ -t/2=t/2 by ring] at A
  have B:holeWeight t≤(1+t)*exp (-t/2):=by
    unfold holeWeight
    apply (div_le_iff₀ E).mpr
    rw [mul_sub,mul_one,mul_assoc (1+t),←exp_add,show -t/2+t=t/2 by ring]
    linarith only [A]
  have C:1+t≤4*exp (t/4):=by linarith [Real.add_one_le_exp (t/4)]
  calc
    _≤(1+t)*exp (-t/2):=B
    _≤4*exp (t/4)*exp (-t/2):=mul_le_mul_of_nonneg_right C (exp_pos _).le
    _=_:=by rw [mul_assoc,←exp_add,show t/4+ -t/2= -t/4 by ring]

theorem holeWeight_L1:IntegrableOn holeWeight (Ioi (0:ℝ)):=by
  apply ((integrableOn_exp_mul_Ioi (a:=(-1/4:ℝ)) (by norm_num) 0).const_mul 4).mono'
  · exact (show Measurable holeWeight by unfold holeWeight;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_of_nonneg (holeWeight_nonneg T)]
    exact (holeWeight_bound T).trans_eq (by rw [show -t/4=(-1/4)*t by ring])

theorem sin_rapidity_bound(u:ℝ){t:ℝ}(T:0<t):|sin (u*t)/t|≤|u|:=by
  rw [abs_div,abs_of_pos T]
  apply (div_le_iff₀ T).mpr
  exact (abs_sin_le_abs (x:=u*t)).trans_eq (by rw [abs_mul,abs_of_pos T])

theorem cos_rapidity_bound(u:ℝ){t:ℝ}(T:0<t):|(1-cos (u*t))/t|≤|u|:=by
  rw [abs_div,abs_of_pos T]
  apply (div_le_iff₀ T).mpr
  have L:=lipschitzWith_cos.dist_le_mul (u*t) 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,cos_zero,NNReal.coe_one,one_mul,abs_sub_comm (cos (u*t))] at L
  exact L.trans_eq (by rw [abs_mul,abs_of_pos T])

def holePcorrection(g u t:ℝ):ℝ:=physicalQuotient g t*holeWeight t*(sin (u*t)/t)
def holeErelative(g u t:ℝ):ℝ:=physicalQuotient g (-t)*holeWeight t*((1-cos (u*t))/t)
def holeMomentum(g u:ℝ):ℝ:=2*u-8*g^2*(∫t in Ioi (0:ℝ),holePcorrection g u t)
def holeEnergyDifference(g u:ℝ):ℝ:=8*g^2*(∫t in Ioi (0:ℝ),holeErelative g u t)

theorem holeP_L1(g u:ℝ):IntegrableOn (holePcorrection g u) (Ioi (0:ℝ)):=by
  apply (holeWeight_L1.const_mul (‖physicalQuotient g‖*|u|)).mono'
  · unfold holePcorrection
    have C:Measurable holeWeight:=by unfold holeWeight;fun_prop
    exact ((physicalQuotient g).continuous.measurable.mul C |>.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holePcorrection
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have B:|physicalQuotient g t|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm t
    exact (mul_le_mul (mul_le_mul_of_nonneg_right B (holeWeight_nonneg T)) (sin_rapidity_bound u T)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (holeWeight_nonneg T))).trans_eq (by ring)

theorem holeErelative_L1(g u:ℝ):IntegrableOn (holeErelative g u) (Ioi (0:ℝ)):=by
  apply (holeWeight_L1.const_mul (‖physicalQuotient g‖*|u|)).mono'
  · unfold holeErelative
    have C:Measurable holeWeight:=by unfold holeWeight;fun_prop
    exact (((physicalQuotient g).continuous.measurable.comp measurable_neg).mul C |>.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holeErelative
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have B:|physicalQuotient g (-t)|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm (-t)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right B (holeWeight_nonneg T)) (cos_rapidity_bound u T)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (holeWeight_nonneg T))).trans_eq (by ring)

#print axioms holeP_L1
#print axioms holeErelative_L1
end AdS5CFT4.Perturbative.BES.Cusp
