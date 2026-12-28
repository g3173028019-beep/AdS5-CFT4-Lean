import AdS5CFT4.Localization.DGWGeneratingPrimitives
/-! # Two true signed integrals of the all-rank generating kernel
Dorigoni--Green--Wen--Xie arXiv:2210.14038 Eq.2.4,
at every fixed real 0≤z<1. Actual absolute integrability is proved
through the injective positive Jacobian and compact continuity of
both transformed integrands, so zero is not a default divergent
Bochner integral. No interchange of the rank series with integration
or modular lattice sum is asserted.
-/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def ordinary(z u:ℝ):ℝ:=(1+u)*kernel z u
def mu:=volume.restrict (Ioi (0:ℝ))
theorem ordinary_cont{z:ℝ}(Z:0≤z)(Z1:z<1):ContinuousOn (ordinary z) (Icc (-1:ℝ) 1):=by
  apply ContinuousOn.mul _ (kernel_cont Z Z1)
  fun_prop
theorem ordinary_i{z:ℝ}(Z:0≤z)(Z1:z<1):IntegrableOn (ordinary z) chDom:=
  (ordinary_cont Z Z1).integrableOn_Icc.mono_set (fun _ u↦inside u)
theorem weighted_i{z:ℝ}(Z:0≤z)(Z1:z<1):IntegrableOn (weighted z) chDom:=
  (weight_cont Z Z1).integrableOn_Icc.mono_set (fun _ u↦inside u)
theorem dv_pos{u:ℝ}(U:u∈chDom):0<dv u:=by
  unfold dv
  exact div_pos (by norm_num) (sq_pos_of_pos (by linarith [U.2]))

theorem gen_integrable{z:ℝ}(Z:0≤z)(Z1:z<1):
    Integrable (fun t:ℝ↦gen t z) mu:=by
  have E:=integrableOn_image_iff_integrableOn_abs_deriv_smul
     (s:=chDom) (f:=v) (f':=dv) measurableSet_Ioo
     (fun u U↦(v_D U).hasDerivWithinAt) v_inj (fun t↦gen t z)
  rw [v_image] at E
  apply E.mpr
  apply ((ordinary_i Z Z1).const_mul (measureScale z)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chDom) measurableSet_Ioo] with u U
  rw [smul_eq_mul,abs_of_pos (dv_pos U),chart_eq Z Z1 U]
  unfold ordinary
  ring
theorem weighted_integrable{z:ℝ}(Z:0≤z)(Z1:z<1):
    Integrable (fun t:ℝ↦gen t z/sqrt t) mu:=by
  have E:=integrableOn_image_iff_integrableOn_abs_deriv_smul
     (s:=chDom) (f:=v) (f':=dv) measurableSet_Ioo
     (fun u U↦(v_D U).hasDerivWithinAt) v_inj (fun t↦gen t z/sqrt t)
  rw [v_image] at E
  apply E.mpr
  apply ((weighted_i Z Z1).const_mul (measureScale z)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chDom) measurableSet_Ioo] with u U
  rw [smul_eq_mul,abs_of_pos (dv_pos U),weighted_chart Z Z1 U]

theorem ordinary_integral{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫u in (-1:ℝ)..1,ordinary z u)=2/3*(A z)^(-3/2:ℝ):=by
  have E:ordinary z=fun u↦kernel z u+u*kernel z u:=by
    funext u;unfold ordinary;ring
  rw [E,intervalIntegral.integral_add]
  · rw [eval_kernel Z Z1,odd_vanish Z Z1,add_zero]
  · exact (kernel_cont Z Z1).intervalIntegrable_of_Icc (by norm_num)
  · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num) 
    exact continuous_id.continuousOn.mul (kernel_cont Z Z1)

theorem gen_integral{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫t,gen t z ∂mu)=z^2/(4*(1-z)^3):=by
  have E:=integral_image_eq_integral_abs_deriv_smul
    (s:=chDom) (f:=v) (f':=dv) measurableSet_Ioo
    (fun u U↦(v_D U).hasDerivWithinAt) v_inj (fun t↦gen t z)
  rw [v_image] at E
  change (∫t in Ioi (0:ℝ),gen t z)=_
  rw [E]
  have H:(∫u in chDom,|dv u|•gen (v u) z)=∫u in chDom,measureScale z*ordinary z u:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u U;dsimp;rw [abs_of_pos (dv_pos U),chart_eq Z Z1 U]
    unfold ordinary;ring
  rw [H,integral_const_mul]
  unfold chDom
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),ordinary_integral Z Z1]
  have P:0<A z:=by unfold A;linarith
  have N:1-z≠0:=by linarith
  unfold measureScale
  have F:(A z)^(-3/2:ℝ)*(A z)^(-3/2:ℝ)=(A z)^(-3:ℝ):=by
    rw [←Real.rpow_add P];congr 1;ring
  calc _ = z^2/4*((A z)^(-3/2:ℝ)*(A z)^(-3/2:ℝ)):=by ring
       _ = _:=by
         rw [F,show (-3:ℝ)= -(3:ℝ) by ring,Real.rpow_neg P.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,A]
         field_simp [N] <;>ring
theorem weighted_integral{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫t,gen t z/sqrt t ∂mu)=0:=by
  have E:=integral_image_eq_integral_abs_deriv_smul
    (s:=chDom) (f:=v) (f':=dv) measurableSet_Ioo
    (fun u U↦(v_D U).hasDerivWithinAt) v_inj (fun t↦gen t z/sqrt t)
  rw [v_image] at E
  change (∫t in Ioi (0:ℝ),gen t z/sqrt t)=0
  rw [E]
  have H:(∫u in chDom,|dv u|•(gen (v u) z/sqrt (v u)))=∫u in chDom,measureScale z*weighted z u:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u U;dsimp;rw [abs_of_pos (dv_pos U),weighted_chart Z Z1 U]
  rw [H,integral_const_mul]
  unfold chDom
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),eval_weighted Z Z1,mul_zero]
#print axioms gen_integrable
#print axioms weighted_integrable
#print axioms gen_integral
#print axioms weighted_integral
end AdS5CFT4.Localization.DGWGeneratingAlgebra
