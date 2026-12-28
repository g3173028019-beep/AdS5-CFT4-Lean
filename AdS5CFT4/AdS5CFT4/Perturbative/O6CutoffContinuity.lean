import AdS5CFT4.Perturbative.O6ArbitraryCutoffDensity

/-! Parameter continuity of the true compact-channel operator in
operator norm at every finite B. The argument uses actual joint
kernel continuity on the compact pair domain and the measured
uniform integral bound, not a formal differentiation of TBA. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainCont:IsFiniteMeasure (volume:Measure Domain):=
  ⟨by rw [real_domain_volume];norm_num⟩

def rowMap(B:ℝ):C(Domain×Domain,ℝ):=
  ⟨fun xy=>B*kernel (B*((xy.1:ℝ)-(xy.2:ℝ))),
    continuous_const.mul (kernel_cont.comp (by fun_prop))⟩

theorem rowMap_cont:Continuous rowMap:=by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun xy:ℝ×(Domain×Domain)=>xy.1*kernel (xy.1*((xy.2.1:ℝ)-(xy.2.2:ℝ))))
  exact continuous_fst.mul (kernel_cont.comp (by fun_prop))

theorem row_integral(B:ℝ)(f:H)(x:Domain):
    (op B) f x=∫y:Domain,rowMap B (x,y)*f y:=by
  rw [op_eval]
  unfold applyKernel
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change B*(kernel (B*((x:ℝ)-(y:ℝ)))*f y)=
    B*kernel (B*((x:ℝ)-(y:ℝ)))*f y
  ring

theorem row_integrable(B:ℝ)(f:H)(x:Domain):Integrable (fun y:Domain=>rowMap B (x,y)*f y):=
  (((rowMap B).continuous.comp (by fun_prop)).mul f.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem op_diff_bound(B C:ℝ):‖op B-op C‖≤2*‖rowMap B-rowMap C‖:=by
  apply (ContinuousLinearMap.opNorm_le_iff (by positivity:0≤2*‖rowMap B-rowMap C‖)).2
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖(op B) f x-(op C) f x‖≤_
  rw [row_integral,row_integral,←integral_sub (row_integrable B f x) (row_integrable C f x)]
  have E:(fun y:Domain=>rowMap B (x,y)*f y-rowMap C (x,y)*f y)=
      fun y=>(rowMap B-rowMap C) (x,y)*f y:=by
    funext y
    change _=(rowMap B (x,y)-rowMap C (x,y))*f y
    ring
  rw [E]
  have N:=norm_integral_le_of_norm_le_const (μ:=(volume:Measure Domain))
    (C:=‖rowMap B-rowMap C‖*‖f‖) (f:=fun y:Domain=>(rowMap B-rowMap C) (x,y)*f y)
    (ae_of_all _ (fun y=>by
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
        (norm_nonneg _) (norm_nonneg _)))
  rw [domain_mass] at N
  exact N.trans_eq (by ring)

theorem actual_drive_cont(m:ℝ):Continuous (drive m):=by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun xy:ℝ×Domain=>m*cosh (xy.1*(xy.2:ℝ)))
  fun_prop

def cutoffState(m B:ℝ):H:=(Ring.inverse (1-op B)) (drive m B)

theorem cutoff_positive_agrees(m:ℝ){B:ℝ}(P:0<B):cutoffState m B=densityAll m P:=by
  have E:(densityUnit P:L)=1-op B:=by unfold densityUnit;rw [Units.val_oneSub]
  unfold cutoffState densityAll
  rw [←E,Ring.inverse_unit]

theorem cutoff_zero(m:ℝ):cutoffState m 0=ContinuousMap.const Domain m:=by
  have E:op 0=0:=by
    ext f x
    rw [op_eval]
    unfold applyKernel
    simp
  unfold cutoffState
  rw [E,sub_zero,Ring.inverse_one]
  ext x
  change m*cosh (0*(x:ℝ))=m
  simp

theorem cutoff_eq(m:ℝ){B:ℝ}(B0:0≤ B):
    cutoffState m B=drive m B+op B (cutoffState m B):=by
  by_cases P:0<B
  · rw [cutoff_positive_agrees m P];exact density_eq m P
  · have Z:B=0:=le_antisymm (le_of_not_gt P) B0
    rw [Z,cutoff_zero]
    ext x
    rw [ContinuousMap.add_apply,op_eval]
    unfold applyKernel drive
    change m=m*cosh (0*(x:ℝ))+0*_
    simp

theorem intervalMass_mono {B C:ℝ}(P:B≤ C):intervalMass B≤ intervalMass C:=by
  unfold intervalMass
  apply setIntegral_mono_set physical_kernel_L1.integrableOn
      (ae_of_all _ (fun x=>(physical_kernel_positive x).le))
  apply ae_of_all
  intro x H
  constructor <;>linarith [H.1,H.2]

theorem local_op_bound {B C:ℝ}(C0:0≤ C)(P:C≤ B+1):‖op C‖≤ intervalMass (B+1):=by
  by_cases R:0<C
  · exact (exact_op_norm R).trans (intervalMass_mono P)
  · have Z:C=0:=le_antisymm (le_of_not_gt R) C0
    rw [Z]
    have Q:=op_norm 0
    simp at Q
    exact Q.trans (intervalMass_nonneg _)

#print axioms op_diff_bound
#print axioms cutoff_eq
#print axioms local_op_bound
end AdS5CFT4.Perturbative.O6Dilute
