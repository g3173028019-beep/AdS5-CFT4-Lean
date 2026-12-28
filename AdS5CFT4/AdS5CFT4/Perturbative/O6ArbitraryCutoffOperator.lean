import AdS5CFT4.Perturbative.O6FiniteIntervalMass

/-! Operator norm on the actual compact physical rapidity interval.
The exact measured positive kernel replaces the previous crude
maximum-kernel norm, proving strict contraction at every finite B. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainAll:IsFiniteMeasure (volume:Measure Domain):=
  ⟨by rw [real_domain_volume];norm_num⟩

theorem row_weight_L1(B:ℝ)(x:Domain):
    Integrable (fun y:Domain=>kernel (B*((x:ℝ)-(y:ℝ)))):=
  (kernel_cont.comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem exact_operator_bound {B:ℝ}(P:0<B)(f:H):
    ‖op B f‖≤ intervalMass B*‖f‖:=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (intervalMass_nonneg B) (norm_nonneg _))).2
  intro x
  rw [op_eval]
  unfold applyKernel
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos P]
  have F:Integrable (fun y:Domain=>kernel (B*((x:ℝ)-(y:ℝ)))*‖f‖):=
    (row_weight_L1 B x).mul_const _
  have E:‖∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*f y‖≤
      ∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*‖f‖:=by
    apply norm_integral_le_of_norm_le F
    apply ae_of_all
    intro y
    rw [norm_mul,Real.norm_of_nonneg (physical_kernel_positive _).le]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (physical_kernel_positive _).le
  rw [integral_mul_const] at E
  calc _≤B*((∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ))))*‖f‖):=mul_le_mul_of_nonneg_left E P.le
       _=(B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ))))*‖f‖:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (row_mass_bound P x) (norm_nonneg _)

theorem exact_op_norm {B:ℝ}(P:0<B):‖op B‖≤ intervalMass B:=
  (ContinuousLinearMap.opNorm_le_iff (intervalMass_nonneg B)).2 (exact_operator_bound P)

theorem all_cutoff_contraction {B:ℝ}(P:0<B):‖op B‖<1:=
  (exact_op_norm P).trans_lt (intervalMass_lt_one B)

#print axioms exact_op_norm
#print axioms all_cutoff_contraction
end AdS5CFT4.Perturbative.O6Dilute
