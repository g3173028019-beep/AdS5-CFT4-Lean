import AdS5CFT4.Gauge.CCLPFixedSurface
/-! Actual fixed horizon Killing generator at angular velocity Ω_H,
rather than mistakenly differentiating a variable Killing vector.
The shift square has zero first jet on the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology
def fixedNorm (b qv mv omega s x:ℝ):ℝ:=
  AdS5CFT4.Gauge.CCLP.tangentMetric b b mv qv x s ![1,0,omega,omega] ![1,0,omega,omega]

theorem true_fixed_norm {b qv mv x s omega:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(Cn:cap b qv mv x≠0):
    fixedNorm b qv mv omega s x= -lapse2 b qv mv x+cap b qv mv x*(omega-coRot b qv mv x)^2:=by
  rw [fixedNorm,actual_equal_tangent Xn Rn]
  norm_num [lapse2,coRot]
  field_simp [Cn]
  unfold cap
  ring

theorem B_differentiable {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0):
    DifferentiableAt ℝ (B b qv mv) x:=by
  have H:DifferentiableAt ℝ (R b) x:=by unfold R;fun_prop
  have J:DifferentiableAt ℝ (FF b qv mv) x:=by unfold FF; fun_prop
  unfold B
  exact ((differentiableAt_const _).div (H.const_mul _) (mul_ne_zero Xn Rn)).sub
    (((J.mul_const _).div (H.pow 2) (pow_ne_zero _ Rn)).div_const _)

theorem corot_differentiable {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(Cn:cap b qv mv x≠0):
    DifferentiableAt ℝ (coRot b qv mv) x:=
  ((B_differentiable Xn Rn).neg).div (cap_differentiable Xn Rn) Cn

theorem actual_fixed_horizon_Killing_jet {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)
    (Cn:cap b qv mv x≠0)(hor:horizonP b qv mv x=0)(s:ℝ):
    fixedNorm b qv mv (coRot b qv mv x) s x=0 ∧
    HasDerivAt (fixedNorm b qv mv (coRot b qv mv x) s)
      (-px b mv x/((X b)^2*R b x*cap b qv mv x)) x:=by
  have C:=corot_differentiable Xn Rn Cn
  have H:=cap_differentiable Xn Rn (qv:=qv) (mv:=mv)
  have R0:DifferentiableAt ℝ (R b) x:=by unfold R;fun_prop
  have L0:lapse2 b qv mv x=0:=by rw [actual_lapse2 Xn Rn Cn,hor,zero_div]
  have E:fixedNorm b qv mv (coRot b qv mv x) s=ᶠ[𝓝 x](fun r=>
      -lapse2 b qv mv r+cap b qv mv r*(coRot b qv mv x-coRot b qv mv r)^2):=by
    filter_upwards [R0.continuousAt.eventually_ne Rn,H.continuousAt.eventually_ne Cn] with r hr hc
    exact true_fixed_norm Xn hr hc
  constructor
  · rw [true_fixed_norm Xn Rn Cn,L0,sub_self]
    norm_num
  · have A:= (actual_horizon_lapse_jet Xn Rn Cn hor).neg
    have Z:= (C.hasDerivAt.const_sub (coRot b qv mv x)).fun_pow 2
    apply ((A.add (H.hasDerivAt.mul Z)).congr_of_eventuallyEq E).congr_deriv
    ring

#print axioms true_fixed_norm
#print axioms actual_fixed_horizon_Killing_jet
end AdS5CFT4.Gauge.CCLPFixed
