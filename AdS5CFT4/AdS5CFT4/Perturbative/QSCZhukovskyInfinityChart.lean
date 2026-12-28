import AdS5CFT4.Perturbative.QSCKonishiGlobalMixed
import AdS5CFT4.Perturbative.QSCShortCutAnalytic

/-! Actual exterior Zhukovsky coordinate at finite
positive g near inverse rapidity w=0. Its reciprocal is
w times a genuine even analytic nonzero scale. This
connects the previous mixed-Q existence theorem with
the literal physical Laurent ansatz in x, not a separate
arbitrary analytic source. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Set Metric
open AdS5CFT4.Perturbative.QSC.ShortCut (slit exterior exterior_spec exterior_unique)
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def infinityRad(g:ℝ)(w:ℂ):ℂ:=(1-4*(g:ℂ)^2*w^2)^((1/2:ℂ))
def infinityScale(g:ℝ)(w:ℂ):ℂ:=2*(g:ℂ)/(1+infinityRad g w)

theorem infinityRad_sq(g:ℝ)(w:ℂ):(infinityRad g w)^2=1-4*(g:ℂ)^2*w^2:=by
  unfold infinityRad
  rw [←cpow_mul_nat,show (1/2:ℂ)*((2:ℕ):ℂ)=1 by norm_num,cpow_one]

theorem infinity_scale_zero(g:ℝ):infinityScale g 0=(g:ℂ):=by
  simp [infinityScale,infinityRad]
  ring

theorem infinity_scale_even(g:ℝ):Function.Even (infinityScale g):=by
  intro w
  simp only [infinityScale,infinityRad,neg_sq]

theorem infinity_scale_analytic(g:ℝ):AnalyticAt ℂ (infinityScale g) 0:=by
  have A:AnalyticAt ℂ (fun w:ℂ=>1-4*(g:ℂ)^2*w^2) 0:=by fun_prop
  have B:AnalyticAt ℂ (infinityRad g) 0:=A.cpow (analyticAt_const (v:=(1/2:ℂ))) (by simp)
  have C:AnalyticAt ℂ (fun w=>1+infinityRad g w) 0:=(analyticAt_const (v:=(1:ℂ))).add B
  have D:AnalyticAt ℂ (fun _:ℂ=>2*(g:ℂ)) 0:=analyticAt_const
  have N:(1:ℂ)+infinityRad g 0≠0:=by simp [infinityRad]
  exact D.div C N

theorem infinity_scale_equation(g:ℝ)(w:ℂ)(N:1+infinityRad g w≠0):
    infinityScale g w=(g:ℂ)*(1+w^2*(infinityScale g w)^2):=by
  have E:=infinityRad_sq g w
  unfold infinityScale
  field_simp [N]
  linear_combination -(g:ℂ)*E

theorem infinity_chart_radius(g:ℝ)(G:0<g):
    ∃ρ:ℝ,0<ρ ∧ ∀w:ℂ,‖w‖<ρ→
      1+infinityRad g w≠0 ∧ infinityScale g w≠0 ∧ ‖w*infinityScale g w‖<1:=by
  have A:ContinuousAt (infinityScale g) 0:=(infinity_scale_analytic g).continuousAt
  have B:ContinuousAt (infinityRad g) 0:=by
    have H:AnalyticAt ℂ (fun w:ℂ=>1-4*(g:ℂ)^2*w^2) 0:=by fun_prop
    exact (H.cpow (analyticAt_const (v:=(1/2:ℂ))) (by simp)).continuousAt
  have N:∀ᶠ w in 𝓝 (0:ℂ),1+infinityRad g w≠0:=
    (continuousAt_const.add B).eventually_ne (by simp [infinityRad])
  have S:∀ᶠ w in 𝓝 (0:ℂ),infinityScale g w≠0:=
    A.eventually_ne (by rw [infinity_scale_zero];exact Complex.ofReal_ne_zero.mpr G.ne')
  have T:∀ᶠ w in 𝓝 (0:ℂ),‖w*infinityScale g w‖<1:=
    (continuousAt_id.mul A).norm.eventually_lt continuousAt_const (by simp)
  have J:∀ᶠ w in 𝓝 (0:ℂ),1+infinityRad g w≠0 ∧ infinityScale g w≠0 ∧ ‖w*infinityScale g w‖<1:=by
    filter_upwards [N,S,T] with w N S T
    exact ⟨N,S,T⟩
  obtain ⟨ρ,ρ0,H⟩:=Metric.mem_nhds_iff.mp J
  exact ⟨ρ,ρ0,fun w W=>H (by simpa [mem_ball,dist_eq_norm] using W)⟩

theorem upper_slit(g:ℝ)(z:ℂ)(Z:0<z.im):z∈slit g:=by
  intro H
  change z.im=0 ∧ _ at H
  linarith [H.1]

private theorem quad_shell(g w y:ℂ)(W:w≠0)(Y:y≠0)(Q:y=g*(1+w^2*y^2)):
    g*((w*y)⁻¹+w*y)=w⁻¹:=by
  field_simp [W,Y]
  linear_combination -Q

theorem reciprocal_exterior_chart(g:ℝ)(G:0<g)(z:ℂ)(Z:0<z.im)
    (N:1+infinityRad g z⁻¹≠0)(S:infinityScale g z⁻¹≠0)(T:‖z⁻¹*infinityScale g z⁻¹‖<1):
    (exterior g z)⁻¹=z⁻¹*infinityScale g z⁻¹:=by
  let w:=z⁻¹
  let y:=infinityScale g w
  let v:=w*y
  have Z0:z≠0:=upper_nonzero z Z
  have W0:w≠0:=inv_ne_zero Z0
  have V0:v≠0:=mul_ne_zero W0 S
  have Q:y=(g:ℂ)*(1+w^2*y^2):=infinity_scale_equation g w N
  have E:rapidity g v⁻¹=w⁻¹:=by
    unfold rapidity
    rw [inv_inv]
    exact quad_shell (g:ℂ) w y W0 S Q
  have K:1<‖v⁻¹‖:=by rw [norm_inv];exact (one_lt_inv₀ (norm_pos_iff.mpr V0)).mpr T
  have A:=exterior_unique g G (exterior_spec g z G (upper_slit g z Z)).1 K
    (by rw [(exterior_spec g z G (upper_slit g z Z)).2,E];simp [w])
  rw [A,inv_inv]

#print axioms infinity_scale_analytic
#print axioms infinity_chart_radius
#print axioms reciprocal_exterior_chart
end AdS5CFT4.Perturbative.QSC.MixedQ
