import AdS5CFT4.Gauge.JPLeadingMixedConstraint
/-! The same actual leading solution gives the boundary stress
normalizable coefficient. No perfect-fluid stress was assumed:
each UV coefficient is the actual derivative of its log warp at
x=0 multiplied by Δ, with the correct Lorentz sign, and original
Milne longitudinal τ² factored out. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Filter Set
open scoped Topology
theorem profile_zero(s:ℝ)(i:Fin 4):profile s 0 i=0:=by simp [profile,A,m]
theorem profile_zero_jet(s:ℝ)(i:Fin 4):HasDerivAt (fun x=>profile s x i) (w s i/2) 0:=by
  have U:=((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)
  have V:=((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num)
  unfold profile A m w
  apply (((U.add V).div_const 2).add (((U.sub V).div_const (4*delta s)).const_mul (b s i))).congr_deriv
  norm_num
  ring
theorem true_exp_warp_uv(s:ℝ)(i:Fin 4):
    Tendsto (fun x=>(exp (profile s x i)-1)/x) (𝓝[≠] (0:ℝ)) (𝓝 (w s i/2)):=by
  have H:HasDerivAt (fun x=>exp (profile s x i)) (w s i/2) 0:=by
    simpa [profile_zero] using (profile_zero_jet s i).exp
  have E:=H.tendsto_slope_zero
  simpa [profile_zero,Real.exp_zero,sub_zero,div_eq_mul_inv,mul_comm] using E
theorem actual_UV_coefficient(s:ℝ)(i:Fin 4):
    Tendsto (fun x=>delta s*(exp (profile s x i)-1)/x) (𝓝[≠] (0:ℝ)) (𝓝 (b s i/2)):=by
  have H:=(true_exp_warp_uv s i).const_mul (delta s)
  have E:delta s*(w s i/2)=b s i/2:=by unfold w;field_simp [(delta_pos s).ne']
  rw [E] at H
  apply H.congr'
  filter_upwards with x
  ring
theorem true_stress_pressures(s:ℝ):
    -(b s 0/2)=1∧b s 1/2=s-1∧b s 2/2=1-s/2∧b s 3/2=1-s/2:=by
  norm_num [b]
  <;>constructor <;>ring
theorem actual_isotropy_iff(s:ℝ):b s 1/2=b s 2/2↔s=4/3:=by
  constructor
  · intro H;norm_num [b] at H;linarith
  · rintro rfl;norm_num [b]
#print axioms actual_UV_coefficient
#print axioms actual_isotropy_iff
end AdS5CFT4.Gauge.JP
