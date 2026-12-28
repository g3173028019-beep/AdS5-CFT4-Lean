import AdS5CFT4.Gauge.STULongUVSecondRemainder
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
theorem actual_uv_second_bound(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    ∃D:ℝ→(State15→L[ℂ]State15),∃K δ:ℝ,0<K∧0<δ∧δ≤1∧∀t∈Ioo 0 δ,
      uvRankOperator Q h s (k:ℂ) t=uvRankOperator Q h s (k:ℂ) 0+t^2 • D t∧
      ‖D t‖≤K∧‖D t-D 0‖≤K*t:=by
  obtain ⟨D,DA,ρ,rp,DE⟩:=actual_uv_second_remainder Q h hs hk
  obtain ⟨B,BA,σ,sp,BE⟩:=analytic_divided_difference DA
  obtain ⟨η,ep,H⟩:=Metric.continuousAt_iff.mp BA.continuousAt (1:ℝ) (by norm_num)
  let δ:=min 1 (min ρ (min σ η))
  have dp:0<δ:=lt_min one_pos (lt_min rp (lt_min sp ep))
  have d1:δ≤1:=min_le_left ..
  have dρ:δ≤ρ:=(min_le_right ..).trans (min_le_left ..)
  have dσ:δ≤σ:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have dη:δ≤η:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let K:=‖D 0‖+‖B 0‖+1
  refine ⟨D,K,δ,by unfold K;positivity,dp,d1,?_⟩
  intro t ht
  have T:‖t‖=t:=by rw [Real.norm_eq_abs,abs_of_pos ht.1]
  have A:=DE t (by rw [T];exact ht.2.trans_le dρ)
  have E:D t=D 0+t • B t:=by simpa only [zero_add] using BE t (by rw [T];exact ht.2.trans_le dσ)
  have V:dist t 0<η:=by rw [dist_zero_right,T];exact ht.2.trans_le dη
  have V0:=H V
  rw [dist_eq_norm] at V0
  have V1:=norm_add_le (B t-B 0) (B 0)
  rw [sub_add_cancel] at V1
  have BB:‖B t‖≤‖B 0‖+1:=by linarith
  have DD:‖D t-D 0‖≤t*(‖B 0‖+1):=by
    rw [E,add_sub_cancel_left,norm_smul,T]
    exact mul_le_mul_of_nonneg_left BB ht.1.le
  have Dt:‖D t‖≤K:=by
    have G:=norm_add_le (D t-D 0) (D 0)
    rw [sub_add_cancel] at G
    have L:t≤1:=(ht.2.trans_le d1).le
    unfold K
    nlinarith [mul_le_mul_of_nonneg_right L (by positivity:0≤‖B 0‖+1)]
  refine ⟨A,Dt,?_⟩
  exact DD.trans (by unfold K;nlinarith [mul_nonneg ht.1.le (norm_nonneg (D 0))])
#print axioms actual_uv_second_bound
end AdS5CFT4.Gauge.STULongDual
