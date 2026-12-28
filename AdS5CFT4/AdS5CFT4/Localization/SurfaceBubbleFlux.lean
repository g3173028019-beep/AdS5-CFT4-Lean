import AdS5CFT4.Localization.SurfaceBubbleSphere

/-! Outward Euclidean weighted flux for the actual (3.4) source.
The sign is fixed by the x1,x2,y orientation and ordinary outward
sphere normal, with positive point-mass convention. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real MeasureTheory intervalIntegral

noncomputable def fluxDensity (a r θ:ℝ) :=
  r^2*Real.sin θ/sphereY a r θ*
  (2*r*(Real.sin θ)^2*deriv (fun u:ℝ=>source a u (sphereY a r θ)) (sphereU r θ)+
    Real.cos θ*deriv (fun y:ℝ=>source a (sphereU r θ) y) (sphereY a r θ))

theorem sphere_bracket (a r θ:ℝ) :
    -2*r*(Real.sin θ)^2*sphereY a r θ+
      Real.cos θ*(sphereU r θ+a^2-(sphereY a r θ)^2)=
      -r*(2*a+r*Real.cos θ) := by
  unfold sphereY sphereU
  linear_combination (-r*(2*a+r*Real.cos θ))*(Real.sin_sq_add_cos_sq θ)

theorem flux_density_exact {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    fluxDensity a r θ=sphereConnD a r θ := by
  have hs:=sphere_s_pos hr h θ
  have hy:=sphere_y_pos hr h θ
  have hd:0<disc a (sphereU r θ) (sphereY a r θ) := by
    rw [sphere_disc hr h θ];positivity
  unfold fluxDensity
  rw [(first_u hd).deriv,(first_y hd).deriv]
  unfold zu zy
  rw [sphere_root hr h θ]
  calc
    _ = (2*a^2*Real.sin θ/(r*(sphereS a r θ)^3))*
      (-2*r*(Real.sin θ)^2*sphereY a r θ+
       Real.cos θ*(sphereU r θ+a^2-(sphereY a r θ)^2)) := by
      field_simp [ne_of_gt hr,ne_of_gt hs,ne_of_gt hy]
    _ = _ := by
      rw [sphere_bracket]
      unfold sphereConnD
      field_simp [ne_of_gt hr,ne_of_gt hs]

theorem sphereConnD_cont {a r:ℝ} (hr:0<r) (h:r<a) : Continuous (sphereConnD a r) := by
  have A:Continuous (fun θ:ℝ=>-2*a^2*(2*a+r*Real.cos θ)*Real.sin θ) := by fun_prop
  have B:Continuous (fun θ:ℝ=>(sphereS a r θ)^3) := by unfold sphereS;fun_prop
  exact A.div B (fun θ=>pow_ne_zero _ (sphere_s_pos hr h θ).ne')

theorem actual_weighted_outward_flux {a r:ℝ} (hr:0<r) (h:r<a) :
    2*Real.pi*(∫ θ in (0:ℝ)..Real.pi,fluxDensity a r θ)=-2*Real.pi := by
  simp_rw [flux_density_exact hr h]
  have H:=integral_eq_sub_of_hasDerivAt
    (fun θ _=>sphereConn_deriv hr h θ) ((sphereConnD_cont hr h).intervalIntegrable 0 Real.pi)
  rw [H,sphere_conn_north hr h,sphere_conn_south hr h]
  ring

#print axioms actual_weighted_outward_flux
end AdS5CFT4.Localization.SurfaceBubble
