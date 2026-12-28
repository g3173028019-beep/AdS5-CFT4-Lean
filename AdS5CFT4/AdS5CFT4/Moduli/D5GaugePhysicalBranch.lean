import AdS5CFT4.Moduli.D5GaugeQuadratic
/-! The selected perturbed fixed-charge branch really stays in
the noncritical electric domain near zero perturbation. Its
electric response has zero first derivative, so the original
unperturbed electric background is the actual linearized one.
This distinguishes the true quadratic probe calculation from
claiming a solution of all nonlinear mixed gauge constraints. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Real Filter Set Localization.D5Flux
open scoped Topology

def eProfile(θ U V t:ℝ):ℝ:=optElectric θ (balance θ) (1+t^2*U) (t^2*V)

theorem actual_eProfile_zero{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    eProfile θ U V 0=cos θ:=by simpa [eProfile] using (actual_electric_base T).1

theorem eProfile_even(θ U V t:ℝ):eProfile θ U V (-t)=eProfile θ U V t:=by
  simp [eProfile,neg_sq]

theorem actual_eProfile_differentiable{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    HasDerivAt (eProfile θ U V) 0 0:=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  have A:HasDerivAt (fun t:ℝ=>1+t^2*U) 0 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const U).const_add 1
  have B:HasDerivAt (fun t:ℝ=>t^2*V) 0 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const V
  have C:HasDerivAt (fun t:ℝ=>sqrt (1+t^2*U+t^2*V)) 0 0:=by
    have H:=(A.add B).sqrt (by norm_num)
    convert H using 1 <;>norm_num
  have D:HasDerivAt (fun t:ℝ=>(fixedQ θ (balance θ))^2/(1+t^2*U)) 0 0:=by
    have H:=(hasDerivAt_const (0:ℝ) ((fixedQ θ (balance θ))^2)).div A (by norm_num)
    convert H using 1 <;>norm_num
  have P:0<(sin θ)^8+(fixedQ θ (balance θ))^2/1:=by positivity
  have E:HasDerivAt (fun t:ℝ=>Wnorm θ (balance θ) (1+t^2*U)) 0 0:=by
    have H:=(D.const_add ((sin θ)^8)).sqrt (by simpa using P.ne')
    unfold Wnorm
    convert H using 1 <;>norm_num
  have W:Wnorm θ (balance θ) 1>0:=sqrt_pos.mpr P
  have H:=(C.const_mul (fixedQ θ (balance θ))).div (A.mul E) (by simpa using W.ne')
  unfold eProfile optElectric
  convert H using 1 <;>norm_num

theorem actual_near_eProfile_admissible{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    ∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*U ∧ 0<1+t^2*U+t^2*V ∧
      eProfile θ U V t∈Ioo (-1:ℝ) 1:=by
  have A:ContinuousAt (fun t:ℝ=>1+t^2*U) 0:=by fun_prop
  have B:ContinuousAt (fun t:ℝ=>1+t^2*U+t^2*V) 0:=by fun_prop
  have C:ContinuousAt (eProfile θ U V) 0:=(actual_eProfile_differentiable T U V).continuousAt
  have E0:=actual_eProfile_zero T U V
  have H:cos θ∈Ioo (-1:ℝ) 1:=by
    rw [←saddle_field T]
    exact (optimal_field T (balance θ)).1
  have G:∀ᶠ t:ℝ in 𝓝 0,eProfile θ U V t∈Ioo (-1:ℝ) 1:=by
    apply C.preimage_mem_nhds
    rw [E0]
    exact Ioo_mem_nhds H.1 H.2
  have D1:∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*U:=by
    change (fun t:ℝ=>1+t^2*U)⁻¹' Ioi (0:ℝ) ∈𝓝 0
    apply A.preimage_mem_nhds;apply Ioi_mem_nhds;norm_num
  have D2:∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*U+t^2*V:=by
    change (fun t:ℝ=>1+t^2*U+t^2*V)⁻¹' Ioi (0:ℝ) ∈𝓝 0
    apply B.preimage_mem_nhds;apply Ioi_mem_nhds;norm_num
  filter_upwards [D1,D2,G] with t ht hu he
  exact ⟨ht,hu,he⟩

/-- Actual internal potential a(t,r)K. For any genuinely
differentiable external amplitude, mixed gauge curvature is
its true derivative times the already derived orthonormal K.
Internal curvature is a times the actual dK pulled back above. -/
theorem actual_mixed_from_one_form(A B x d:ℝ)(u:ℝ→ℝ)(hu:HasDerivAt u d x)(i:Fin 4):
    HasDerivAt (fun t=>u t*k4 A B i) (d*k4 A B i) x:=hu.mul_const _

theorem actual_internal_from_one_form(a A B:ℝ):
    deriv (fun t=>a*K_B t B) A-deriv (fun t=>a*K_A A t) B=
      a*(2*(sin A)^2*sin B):=by
  have H:HasDerivAt (fun t=>K_B t B)
      (-((-sin A)*sin A+cos A*cos A)*sin B) A:=by
    rw [show (fun t=>K_B t B)=(fun t=> -(cos t*sin t*sin B)) from funext (fun t=>K_B_true t B)]
    convert (((hasDerivAt_cos A).mul (hasDerivAt_sin A)).mul_const (sin B)).neg using 1 <;>ring
  have J:HasDerivAt (K_A A) (-sin B) B:=by
    rw [show K_A A=cos from funext (fun t=>K_A_true A t)]
    exact hasDerivAt_cos B
  rw [(H.const_mul a).deriv,(J.const_mul a).deriv]
  linear_combination -(a*sin B)*(sin_sq_add_cos_sq A)

#print axioms actual_eProfile_differentiable
#print axioms actual_near_eProfile_admissible
#print axioms actual_mixed_from_one_form
#print axioms actual_internal_from_one_form
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
