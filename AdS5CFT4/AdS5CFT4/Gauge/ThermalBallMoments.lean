import AdS5CFT4.Gauge.ThermalBallTrialLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Exact elementary area coefficient integrals for the 5d thermal
ball. t=cos θ and the unit S² area density lead to angular weight
(1−t²)^(3/2)=ang³. Evaluate four required odd moments via actual
antiderivatives in ang, not a numeric fit or an AdS4 coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set MeasureTheory
open scoped Interval
def moment (k:ℕ) (t:ℝ):ℝ:=t^(2*k+1)*(ang t)^3
def primitive0 (t:ℝ):ℝ:= -(ang t)^5/5
def primitive1 (t:ℝ):ℝ:=primitive0 t+(ang t)^7/7
def primitive2 (t:ℝ):ℝ:=primitive0 t+2*(ang t)^7/7-(ang t)^9/9
def primitive3 (t:ℝ):ℝ:=primitive0 t+3*(ang t)^7/7-3*(ang t)^9/9+(ang t)^11/11
theorem primitive0_jet {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt primitive0 (moment 0 t) t:=by
  unfold primitive0 moment
  apply ((((ang_jet ht).pow 5).neg).div_const 5).congr_deriv
  field_simp [(ang_pos ht).ne'] <;>ring
theorem primitive1_jet {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt primitive1 (moment 1 t) t:=by
  unfold primitive1
  apply ((primitive0_jet ht).fun_add (((ang_jet ht).pow 7).div_const 7)).congr_deriv
  unfold moment
  field_simp [(ang_pos ht).ne']
  ring_nf
  have A:=ang_sq ht
  rw [show ang t^6=ang t^4*ang t^2 by ring,A]
  ring
theorem primitive2_jet {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt primitive2 (moment 2 t) t:=by
  unfold primitive2
  apply (((primitive0_jet ht).fun_add ((((ang_jet ht).pow 7).const_mul 2).div_const 7)).fun_sub
    (((ang_jet ht).pow 9).div_const 9)).congr_deriv
  unfold moment
  field_simp [(ang_pos ht).ne']
  ring_nf
  have A:=ang_sq ht
  have E:t^2=1-(ang t)^2:=by linarith
  rw [show t^5=t*(t^2)^2 by ring,E]
  ring
theorem primitive3_jet {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt primitive3 (moment 3 t) t:=by
  unfold primitive3
  apply ((((primitive0_jet ht).fun_add ((((ang_jet ht).pow 7).const_mul 3).div_const 7)).fun_sub
    ((((ang_jet ht).pow 9).const_mul 3).div_const 9)).fun_add (((ang_jet ht).pow 11).div_const 11)).congr_deriv
  unfold moment
  field_simp [(ang_pos ht).ne']
  ring_nf
  have E:t^2=1-(ang t)^2:=by linarith [ang_sq ht]
  rw [show t^7=t*(t^2)^3 by ring,E]
  ring
theorem angle_cont:Continuous ang:=by unfold ang;fun_prop
theorem moment_cont(k:ℕ):Continuous (moment k):=by unfold moment;exact (continuous_id.pow _).mul (angle_cont.pow 3)
theorem moment0_integral:(∫t in (0:ℝ)..1,moment 0 t)=1/5:=by
  have C:Continuous primitive0:=by unfold primitive0;exact (angle_cont.pow 5).neg.div_const 5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn (fun t h=>primitive0_jet h)
    ((moment_cont 0).intervalIntegrable 0 1)]
  norm_num [primitive0,ang]
theorem moment1_integral:(∫t in (0:ℝ)..1,moment 1 t)=2/35:=by
  have C:Continuous primitive1:=by unfold primitive1 primitive0;exact ((angle_cont.pow 5).neg.div_const 5).add ((angle_cont.pow 7).div_const 7)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn (fun t h=>primitive1_jet h)
    ((moment_cont 1).intervalIntegrable 0 1)]
  norm_num [primitive1,primitive0,ang]
theorem moment2_integral:(∫t in (0:ℝ)..1,moment 2 t)=8/315:=by
  have C:Continuous primitive2:=by unfold primitive2 primitive0;exact (((angle_cont.pow 5).neg.div_const 5).add (((angle_cont.pow 7).const_mul 2).div_const 7)).sub ((angle_cont.pow 9).div_const 9)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn (fun t h=>primitive2_jet h)
    ((moment_cont 2).intervalIntegrable 0 1)]
  norm_num [primitive2,primitive0,ang]
theorem moment3_integral:(∫t in (0:ℝ)..1,moment 3 t)=16/1155:=by
  have C:Continuous primitive3:=by
    unfold primitive3 primitive0
    exact ((((angle_cont.pow 5).neg.div_const 5).add (((angle_cont.pow 7).const_mul 3).div_const 7)).sub
      (((angle_cont.pow 9).const_mul 3).div_const 9)).add ((angle_cont.pow 11).div_const 11)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn (fun t h=>primitive3_jet h)
    ((moment_cont 3).intervalIntegrable 0 1)]
  norm_num [primitive3,primitive0,ang]
theorem firstDensity_poly {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    firstDensity t=moment 0 t/2:=by
  unfold firstDensity angularWeight linCoeff moment
  have A:=ang_sq ht
  field_simp [ht.1.ne']
  linear_combination -ang t*t*A
theorem density0_poly {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    density0 t=(2/25)*moment 1 t+(3/200)*moment 2 t-(99/200)*moment 3 t:=by
  unfold density0 residual0 quad0 middle0 shape shapeD angularWeight linCoeff moment
  have A:=ang_sq ht
  rw [←A]
  field_simp [ht.1.ne']
  ring_nf
  have E:(ang t)^2=1-t^2:=ang_sq ht
  -- the common angular cube factors; replace the remaining angular squares
  rw [show ang t^5=ang t^3*(ang t)^2 by ring,E]
  ring
theorem firstDensity_integral:(∫t:ℝ in Ioo 0 1,firstDensity t)=1/10:=by
  have E:(∫t:ℝ in Ioo 0 1,firstDensity t)=∫t in Ioo 0 1,moment 0 t/2:=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht=>firstDensity_poly ht)
  rw [E,integral_div]
  have H:=moment0_integral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at H
  rw [H];norm_num
theorem density0_integral:(∫t:ℝ in Ioo 0 1,density0 t)= -1/525:=by
  have I(k:ℕ):IntegrableOn (moment k) (Ioo (0:ℝ) 1):=
    (moment_cont k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have E:(∫t:ℝ in Ioo 0 1,density0 t)=∫t in Ioo 0 1,(2/25)*moment 1 t+(3/200)*moment 2 t-(99/200)*moment 3 t:=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht=>density0_poly ht)
  have I12:IntegrableOn (fun t:ℝ=>(2/25)*moment 1 t+(3/200)*moment 2 t) (Ioo (0:ℝ) 1):=
    ((I 1).const_mul (2/25)).add ((I 2).const_mul (3/200))
  rw [E,integral_sub I12 ((I 3).const_mul (99/200)),
    integral_add ((I 1).const_mul (2/25)) ((I 2).const_mul (3/200))]
  simp_rw [integral_const_mul]
  have H1:=moment1_integral
  have H2:=moment2_integral
  have H3:=moment3_integral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at H1 H2 H3
  norm_num [H1,H2,H3]
#print axioms firstDensity_integral
#print axioms density0_integral
end AdS5CFT4.Gauge.ThermalBall
