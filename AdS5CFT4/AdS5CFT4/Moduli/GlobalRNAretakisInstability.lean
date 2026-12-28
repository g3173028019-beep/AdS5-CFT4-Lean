import AdS5CFT4.Moduli.GlobalRNAretakisGrowth
/-! Nonzero horizon charge implies unbounded second radial derivative
if the regular s-wave itself decays on the future horizon. This is a
conditional classical linear statement, not an assertion of global
initial-value existence or a nonlinear black-hole instability. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Filter Set
open scoped Topology

theorem norm_div_limit_diverges {f:ℝ→ℝ}{c:ℝ}(cn:c≠0)
    (T:Tendsto (fun t=>f t/t) atTop (𝓝 c)):
    Tendsto (fun t=>|f t|) atTop atTop:=by
  have cp : 0 < |c| :=abs_pos.mpr cn
  obtain ⟨A,Ah⟩:=Metric.tendsto_atTop.mp T (|c|/2) (by positivity)
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (2*M/|c|)] with t ta tp mt
  have E:=Ah t ta
  rw [Real.dist_eq] at E
  have J:=abs_add_le (c-f t/t) (f t/t)
  rw [sub_add_cancel,abs_sub_comm] at J
  have H : |c|/2 < |f t/t| :=by linarith
  rw [abs_div,abs_of_pos tp] at H
  have I : |c|/2*t < |f t| :=(lt_div_iff₀ tp).mp H
  have K:= (div_le_iff₀ cp).mp mt
  linarith

theorem physical_conditional_Aretakis {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)
    (D:Tendsto (fun t=>U.u t H) atTop (𝓝 0))
    (C:horizonCharge H U 0≠0):
    (∀ t,horizonCharge H U t=horizonCharge H U 0) ∧
      Tendsto (fun t=>U.dr t H) atTop (𝓝 (horizonCharge H U 0/2)) ∧
      Tendsto (fun t=>|U.drr t H|) atTop atTop:=by
  refine ⟨horizon_charge_conserved Lp Hp ex s,
    radial_first_limit Lp Hp ex s D,?_⟩
  have k:0<8/H^2+24/L^2:=by positivity
  have nonzero:-(8/H^2+24/L^2)*horizonCharge H U 0/4≠0:=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr k.ne') C) (by norm_num)
  exact norm_div_limit_diverges nonzero (actual_radial_second_growth Lp Hp ex s D)

#print axioms norm_div_limit_diverges
#print axioms physical_conditional_Aretakis
end AdS5CFT4.Moduli.Global.RN.Aretakis
