import AdS5CFT4.Perturbative.BDSCircleAverage

/-! Actual BDS bare driving resolvent via the exterior Zhukovsky
root, not the full BES-dressed physical kernel. For z=g(x+x⁻¹)
with |x|>1, the Cauchy angle average of 1/(z−2g cosθ)
equals 1/[g(x−x⁻¹)]. This is the logarithmic derivative of the
exterior spectral uniformization, with its physical upper shift. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex MeasureTheory Set
open scoped Interval

theorem winding_pair(θ:ℝ):winding 1 θ*winding (-1) θ=1:=by
  unfold winding
  rw [←Complex.exp_add,show (1:ℤ)*I*(θ:ℂ)+(-1:ℤ)*I*(θ:ℂ)=0 by push_cast;ring]
  simp

theorem winding_cos(θ:ℝ):winding 1 θ+winding (-1) θ=(2*Real.cos θ:ℝ):=by
  unfold winding
  have E:(1:ℤ)*I*(θ:ℂ)=(θ:ℂ)*I:=by push_cast;ring
  have F:(-1:ℤ)*I*(θ:ℂ)=((-θ:ℝ):ℂ)*I:=by push_cast;ring
  rw [E,F,Complex.exp_mul_I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Real.cos_neg,Real.sin_neg]
  push_cast;ring

theorem geom_no_pole {r:ℂ}(R:‖r‖<1)(m:ℤ)(θ:ℝ):1-r*winding m θ≠0:=by
  intro H
  have E:=congrArg norm (sub_eq_zero.mp H)
  rw [norm_one,norm_mul,winding_norm,mul_one] at E
  linarith

theorem exterior_difference_ne {x:ℂ}(X:1<‖x‖):x-x⁻¹≠0:=by
  intro E
  have H:=congrArg norm (sub_eq_zero.mp E)
  rw [norm_inv] at H
  have Q:‖x‖⁻¹<1:=(inv_lt_one₀ (by linarith)).mpr X
  linarith

private theorem rational_resolvent(c a b d:ℂ)(C:c≠0)(A:a≠0)(B:b≠0)(D:d≠0)
    (H:c*(a+b-a*b)=d):(c*a*b)⁻¹=d⁻¹*(a⁻¹+b⁻¹-1):=by
  field_simp [C,A,B,D]
  linear_combination -H

theorem resolvent_point {g z x:ℂ}(G:g≠0)(X:1<‖x‖)(E:z=g*(x+x⁻¹))(θ:ℝ):
    (z-2*g*(Real.cos θ:ℂ))⁻¹=
    (g*(x-x⁻¹))⁻¹*((1-x⁻¹*winding 1 θ)⁻¹+(1-x⁻¹*winding (-1) θ)⁻¹-1):=by
  have N:x≠0:=norm_pos_iff.mp (by linarith)
  have R:‖x⁻¹‖<1:=by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr X
  have A:=geom_no_pole R 1 θ
  have B:=geom_no_pole R (-1) θ
  have D:=exterior_difference_ne X
  have C:z-2*g*(Real.cos θ:ℂ)=g*x*(1-x⁻¹*winding 1 θ)*(1-x⁻¹*winding (-1) θ):=by
    rw [E,show 2*g*(Real.cos θ:ℂ)=g*(winding 1 θ+winding (-1) θ) by rw [winding_cos];push_cast;ring]
    field_simp [N]
    linear_combination -(winding_pair θ)
  rw [C]
  apply rational_resolvent _ _ _ _ (mul_ne_zero G N) A B (mul_ne_zero G D)
  field_simp [N]
  linear_combination -(winding_pair θ)

theorem geom_cont {r:ℂ}(R:‖r‖<1)(m:ℤ):Continuous (fun θ=>(1-r*winding m θ)⁻¹):=
  (continuous_const.sub (continuous_const.mul (by unfold winding;fun_prop))).inv₀ (geom_no_pole R m)

theorem actual_resolvent_mean {g z x:ℂ}(G:g≠0)(X:1<‖x‖)(E:z=g*(x+x⁻¹)):
    circleMean (fun θ=>(z-2*g*(Real.cos θ:ℂ))⁻¹)=(g*(x-x⁻¹))⁻¹:=by
  have R:‖x⁻¹‖<1:=by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr X
  have A:Integrable (fun θ=>(1-x⁻¹*winding 1 θ)⁻¹) circleMeasure:=((geom_cont R 1).intervalIntegrable _ _).1
  have B:Integrable (fun θ=>(1-x⁻¹*winding (-1) θ)⁻¹) circleMeasure:=((geom_cont R (-1)).intervalIntegrable _ _).1
  have C:Integrable (fun _:ℝ=>(1:ℂ)) circleMeasure:=integrable_const _
  have P:=circle_geometric_average R (m:=1) (by norm_num)
  have Q:=circle_geometric_average R (m:= -1) (by norm_num)
  unfold circleMean at *
  simp_rw [resolvent_point G X E]
  rw [integral_const_mul]
  have H:=integral_sub (A.add B) C
  change (∫ θ,(1-x⁻¹*winding 1 θ)⁻¹+(1-x⁻¹*winding (-1) θ)⁻¹-1 ∂circleMeasure)=_ at H
  rw [H]
  simp only [Pi.add_apply]
  rw [integral_add A B]
  have D:(∫ _θ:ℝ,(1:ℂ) ∂circleMeasure)=2*(π:ℂ):=by
    simp [integral_const,Real.volume_Ioc,max_eq_left (by positivity:0≤2*π)]
  rw [D]
  have J:(2*(π:ℂ))⁻¹*(2*(π:ℂ))=1:=inv_mul_cancel₀ (by positivity)
  calc
    _=(g*(x-x⁻¹))⁻¹*((2*(π:ℂ))⁻¹*(∫ θ,(1-x⁻¹*winding 1 θ)⁻¹ ∂circleMeasure)+
      (2*(π:ℂ))⁻¹*(∫ θ,(1-x⁻¹*winding (-1) θ)⁻¹ ∂circleMeasure)-(2*(π:ℂ))⁻¹*(2*(π:ℂ))):=by ring
    _=_:=by rw [P,Q,J];norm_num

#print axioms actual_resolvent_mean
end AdS5CFT4.Perturbative.BDSBare
