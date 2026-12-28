import AdS5CFT4.Localization.BoundaryFlavorWardLimit
/-! Both protected short-sector Ward readouts, using actual
first and second coupling derivatives before the flavour limit.
At a finite synchronized coupling a²>0 neither limiting
spectral weight vanishes (Waddell Eq.3.41 physical input). -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
theorem first_limit(N:ℕ){a:ℝ}(A:0<a):
    Tendsto (fun q:ℕ↦deriv (F N q) (movingS a q)) atTop (𝓝 (-color N*Ω a)):=by
  have T:=(tendsto_const_nhds (x:=color N)).sub ((moving_moments N A 1).div_const 2)
  have E:color N-(precision a)⁻¹^1*MassRadius.step 1 ((N:ℝ)^2)/2= -color N*Ω a:=by
    simp [MassRadius.step,color,precision,Ω]
    field_simp [show 1+a^2≠0 from (prec_pos a).ne']
    ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q Q
  rw [actual_F1 N Q]
  have H:β (movingS a q)*mean N q (β (movingS a q))=scaledMoment N a q 1/2:=by
    simpa [sourceMoment,mean] using source_moment N A Q 1
  rw [H]
  rfl

def ρ(N q:ℕ)(e:ℝ)(s:ℝ):ℝ:=2-(2/color N)*(iteratedDeriv 2 (F N q) s+e*deriv (F N q) s)
theorem rho_limit{N:ℕ}(N0:0<N){a:ℝ}(A:0<a)(e:ℝ)(E:e^2=1):
    Tendsto (fun q:ℕ↦ρ N q e (movingS a q)) atTop (𝓝 ((1+e*Ω a)^2)):=by
  have H:0<color N:=by unfold color;positivity
  have T:=(tendsto_const_nhds (x:=(2:ℝ))).sub
    (((hessian_limit N A).add ((first_limit N A).const_mul e)).const_mul (2/color N))
  have EQ:2-(2/color N)*((N:ℝ)^2*a^2/(2*(1+a^2)^2)+e*(-color N*Ω a))=(1+e*Ω a)^2:=by
    unfold color Ω
    have P:0<(N:ℝ):=by exact_mod_cast N0
    field_simp [P.ne',show (1+a^2)≠0 from (prec_pos a).ne']
    ring_nf
    rw [E]
    ring
  rw [EQ] at T
  exact T

theorem both_limits_pos{a:ℝ}(A:0<a):0<(1+Ω a)^2 ∧ 0<(1-Ω a)^2:=by
  have U:0<1+a^2:=prec_pos a
  have P:0<1+Ω a:=by
    unfold Ω
    rw [show 1+(1-a^2)/(1+a^2)=2/(1+a^2) by field_simp [U.ne'];ring]
    positivity
  have M:0<1-Ω a:=by
    unfold Ω
    rw [show 1-(1-a^2)/(1+a^2)=2*a^2/(1+a^2) by field_simp [U.ne'];ring]
    positivity
  exact ⟨sq_pos_of_pos P,sq_pos_of_pos M⟩
#print axioms rho_limit
#print axioms both_limits_pos
end AdS5CFT4.Localization.BoundaryFlavor
