import AdS5CFT4.Localization.CuspLadderGroundQuotient
import AdS5CFT4.Localization.CuspLadderWeightedGap
/-! Uniform measured separation from the exact zero-angle ground line,
using an independent weighted Hardy estimate and true ground density.
A quantitative stability theorem for every original differentiable
Rayleigh trial, not a full excited spectrum. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def tailConstant(v:ℝ):ℝ:=exp (2*v*log 2)

lemma wd_transfer{a v:ℝ}(V:0 < v)(s:Set ℝ)(S:MeasurableSet s)(F:Trial)
    (A:∀ x∈s,expWeight a x ≤ (ground v x)^2):
    IntegrableOn (wd a (quotient v F)) s ∧ IntegrableOn (wd a (quotient1 v F)) s:=by
  have C:Continuous (quotient v F):=
    continuous_iff_continuousAt.mpr (fun x=>(quotient_jet v F x).continuousAt)
  have M:Measurable (quotient1 v F):=by
    rw [show quotient1 v F=deriv (quotient v F) from funext (fun x=>(quotient_jet v F x).deriv.symm)]
    exact measurable_deriv _
  have W:Continuous (expWeight a):=continuous_exp.comp (continuous_const.mul continuous_id)
  constructor
  · apply ((difference_L1 v V F).integrableOn.mono' (W.mul (C.pow 2)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) S] with x X
    change ‖expWeight a x*(quotient v F x)^2‖ ≤ (difference v F x)^2
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ expWeight a x from (exp_pos _).le) (sq_nonneg _)),←quotient_bound]
    exact mul_le_mul_of_nonneg_right (A x X) (sq_nonneg _)
  · apply ((residual_L1 v V.le F).integrableOn.mono' (W.measurable.mul (M.pow_const 2)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) S] with x X
    change ‖expWeight a x*(quotient1 v F x)^2‖ ≤ (residual v F x)^2
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ expWeight a x from (exp_pos _).le) (sq_nonneg _)),←quotient1_bound]
    exact mul_le_mul_of_nonneg_right (A x X) (sq_nonneg _)

lemma gap_transfer{a v:ℝ}(V:0 < v)(s:Set ℝ)(S:MeasurableSet s)(F:Trial)
    (A:∀ x∈s,expWeight a x ≤ (ground v x)^2)
    (B:∀ x∈s,(ground v x)^2 ≤ tailConstant v*expWeight a x)
    (H:(∫x in s,wd a (quotient v F) x) ≤ (4/v^2)*(∫x in s,wd a (quotient1 v F) x)):
    (∫x in s,(difference v F x)^2) ≤ (tailConstant v*(4/v^2))*(∫x in s,(residual v F x)^2):=by
  have I:=wd_transfer V s S F A
  have C:0 ≤ tailConstant v:=(exp_pos _).le
  have D:0 ≤ 4/v^2:=by positivity
  have J:(∫x in s,(difference v F x)^2) ≤ tailConstant v*(∫x in s,wd a (quotient v F) x):=by
    rw [←integral_const_mul]
    apply integral_mono_ae (difference_L1 v V F).integrableOn (I.1.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) S] with x X
    rw [←quotient_bound,wd,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (B x X) (sq_nonneg _)
  have L:(∫x in s,wd a (quotient1 v F) x) ≤ (∫x in s,(residual v F x)^2):=by
    apply integral_mono_ae I.2 (residual_L1 v V.le F).integrableOn
    filter_upwards [ae_restrict_mem (μ:=volume) S] with x X
    rw [wd,←quotient1_bound]
    exact mul_le_mul_of_nonneg_right (A x X) (sq_nonneg _)
  have E:=mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left L D)) C
  exact J.trans (by simpa only [←mul_assoc] using E)

theorem actual_ground_gap(v:ℝ)(V:0 < v)(F:Trial):
    (∫x,(difference v F x)^2) ≤ (tailConstant v*(4/v^2))*(∫x,(residual v F x)^2):=by
  have A:∀ x∈Ioi (0:ℝ),expWeight (-v) x ≤ (ground v x)^2:=fun x X=>ground_lower_pos v x V.le (mem_Ioi.mp X).le
  have B:∀ x∈Iic (0:ℝ),expWeight v x ≤ (ground v x)^2:=fun x X=>ground_lower_neg v x V.le X
  have I:=wd_transfer V (Ioi 0) measurableSet_Ioi F A
  have J:=wd_transfer V (Iic 0) measurableSet_Iic F B
  have H:=hardy_right v V (quotient v F) (quotient1 v F) (quotient_jet v F) (quotient_zero v F) I.1 I.2
  have L:=hardy_left v V (quotient v F) (quotient1 v F) (quotient_jet v F) (quotient_zero v F) J.1 J.2
  have U:=gap_transfer V (Ioi 0) measurableSet_Ioi F A (fun x _=>positive_tail v x V) H
  have W:=gap_transfer V (Iic 0) measurableSet_Iic F B (fun x _=>negative_tail v x V) L
  have E:=add_le_add W U
  rw [←mul_add,←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (difference_L1 v V F).integrableOn (difference_L1 v V F).integrableOn,
      ←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (residual_L1 v V.le F).integrableOn (residual_L1 v V.le F).integrableOn,
      Iic_union_Ioi,setIntegral_univ,setIntegral_univ] at E
  exact E

theorem actual_zero_spectral_stability(κ:ℝ)(K:0 < κ)(F:Trial):
    (∫x,(difference (nu κ) F x)^2) ≤
    (tailConstant (nu κ)*(4/(nu κ)^2))*((rayleigh κ 0 F-groundEnergy κ 0)*trialNorm F):=by
  have E:=actual_ground_gap (nu κ) (nu_pos κ K) F
  change _ ≤ _*(∫x,(F.v x+q (nu κ) x*F.f x)^2) at E
  rw [full_form κ K F] at E
  rw [actual_zero_energy κ K,neg_div,sub_neg_eq_add]
  exact E

#print axioms actual_ground_gap
#print axioms actual_zero_spectral_stability
end AdS5CFT4.Localization.LadderFinite
