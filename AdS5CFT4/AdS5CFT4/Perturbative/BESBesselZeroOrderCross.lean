import AdS5CFT4.Perturbative.BESAllBesselWronskian
/-! The order-zero term in the AFS reduction needs separate
absolute convergence: the diagonal order-zero period diverges.
Near zero use the vanishing positive-order factor; at infinity
use the actual order-one recurrence instead. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem crossD_zero_meas(m:ℕ):Measurable (crossD 0 m):=
  ((allJ_cont 0).measurable.mul (allJ_cont m).measurable).div measurable_id

theorem crossD_zero_local(m:ℕ)(M:0<m):IntegrableOn (crossD 0 m) (Ioc 0 1):=by
  have H:IntegrableOn (fun _ : ℝ=>(2:ℝ)) (Ioc 0 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  apply H.mono' (crossD_zero_meas m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
  have P:0<x:=X.1
  unfold crossD
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos P]
  apply (div_le_iff₀ P).mpr
  have A:=allJ_raw_bound 0 x
  have B:=allJ_small m M x
  rw [abs_of_pos P] at B
  exact (mul_le_mul_of_nonneg_right A (abs_nonneg _)).trans (by simpa using B)

theorem crossD_zero_identity(m:ℕ)(x:ℝ)(P:0<x):
    crossD 0 m x=crossD 1 m x/x-crossD 2 m x:=by
  have R:=allJ_order_rec 0 x
  norm_num at R
  unfold crossD
  field_simp [P.ne']
  linear_combination (-allJ m x)*R

theorem crossD_zero_tail_point(m:ℕ)(x:ℝ)(X:1<x):
    ‖crossD 0 m x‖≤‖crossD 1 m x‖+‖crossD 2 m x‖:=by
  have P:0<x:=lt_trans zero_lt_one X
  rw [crossD_zero_identity m x P]
  calc
    ‖crossD 1 m x/x-crossD 2 m x‖≤‖crossD 1 m x/x‖+‖crossD 2 m x‖:=norm_sub_le (crossD 1 m x/x) (crossD 2 m x)
    _≤‖crossD 1 m x‖+‖crossD 2 m x‖:=by
      apply add_le_add_left
      rw [norm_div,Real.norm_eq_abs x,abs_of_pos P]
      exact div_le_self (norm_nonneg (crossD 1 m x)) X.le

set_option maxHeartbeats 600000 in
theorem crossD_zero_tail(m:ℕ)(M:0<m):IntegrableOn (crossD 0 m) (Ioi 1):=by
  have sub:Ioi (1:ℝ)⊆Ioi 0:=Ioi_subset_Ioi (by norm_num)
  have A:IntegrableOn (crossD 1 m) (Ioi (1:ℝ)):=(crossD_L1 1 m (by decide) M).mono_set sub
  have B:IntegrableOn (crossD 2 m) (Ioi (1:ℝ)):=(crossD_L1 2 m (by decide) M).mono_set sub
  have C:IntegrableOn (fun x:ℝ=>‖crossD 1 m x‖+‖crossD 2 m x‖) (Ioi 1):=A.norm.add B.norm
  refine C.mono' (crossD_zero_meas m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  exact crossD_zero_tail_point m x X

theorem crossD_zero_L1(m:ℕ)(M:0<m):IntegrableOn (crossD 0 m) (Ioi 0):=by
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (crossD_zero_local m M).union (crossD_zero_tail m M)

theorem cross_period_zeroEven(k:ℕ)(K:0<k):
    (∫x in Ioi 0,crossD 0 (2*k) x)=0:=by
  have M:0<0+2*k:=by omega
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=0)
    (wronskian_cont 0 (0+2*k)).continuousAt.continuousWithinAt
    (fun x X=>wronskian_jet 0 (0+2*k) x X)
    ((crossD_zero_L1 (0+2*k) M).const_mul ((0:ℝ)^2-((0+2*k:ℕ):ℝ)^2))
    (wronskian_limit 0 k)
  rw [integral_const_mul,wronskian_zero 0 (0+2*k) M,sub_zero] at H
  simp only [zero_add,Nat.cast_zero,zero_pow (by decide:2≠0),zero_sub] at H
  exact (mul_eq_zero.mp H).resolve_left (by
    have P:0<(2*k:ℕ):=by omega
    have Q:0<((2*k:ℕ):ℝ):=by exact_mod_cast P
    nlinarith)

#print axioms crossD_zero_L1
#print axioms cross_period_zeroEven
end AdS5CFT4.Perturbative.BES
