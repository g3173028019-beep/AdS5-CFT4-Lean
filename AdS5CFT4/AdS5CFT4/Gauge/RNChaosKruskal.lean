import AdS5CFT4.Gauge.RNChaosTortoise
/-! Actual local charged Kruskal coordinate obtained by inverting
ρ=−exp(2κr*) after subtracting the original simple-root singularity.
The horizon coefficient now depends on the physical charge ratio,
while the radial warp derivative is fixed by the common smooth
normalization ρ′(1)=−1. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real Filter Set
open scoped Topology
def smoothWeight(e u:ℝ):ℝ:=exp (2*kap e*regularPart e u)
def rho(e u:ℝ):ℝ:=(1-u)*smoothWeight e u
def coef(e u:ℝ):ℝ:= -radialFactor e u/(2*(kap e)^2*smoothWeight e u)
theorem weight_pos(e u:ℝ):0<smoothWeight e u:=exp_pos _
theorem rho_horizon(e:ℝ):rho e 1=0:=by simp [rho]
theorem rho_strict {e:ℝ}(ep:e<2):HasStrictDerivAt (rho e) (-1) 1:=by
  have W:=((true_regular_strict ep (le_refl (1:ℝ))).const_mul (2*kap e)).exp
  have D:=((hasStrictDerivAt_id (1:ℝ)).const_sub 1).mul W
  apply D.congr_deriv
  norm_num [rho,smoothWeight,regular_at_horizon]
def radius(e:ℝ)(ep:e<2):ℝ→ℝ:=(rho_strict ep).localInverse (rho e) (-1) 1 (by norm_num)
theorem radius_horizon {e:ℝ}(ep:e<2):radius e ep 0=1:=by
  have H:∀ᶠ r in 𝓝 (1:ℝ),radius e ep (rho e r)=r:=(rho_strict ep).eventually_left_inverse (by norm_num)
  simpa [rho_horizon] using H.self_of_nhds
theorem radius_jet {e:ℝ}(ep:e<2):HasStrictDerivAt (radius e ep) (-1) 0:=by
  simpa [radius,rho_horizon] using (rho_strict ep).to_localInverse (by norm_num:(-1:ℝ)≠0)
theorem inverse_chart {e:ℝ}(ep:e<2):
    (∀ᶠ r in 𝓝 (1:ℝ),radius e ep (rho e r)=r) ∧ (∀ᶠ x in 𝓝 (0:ℝ),rho e (radius e ep x)=x):=by
  refine ⟨(rho_strict ep).eventually_left_inverse (by norm_num),?_⟩
  simpa [radius,rho_horizon] using (rho_strict ep).eventually_right_inverse (by norm_num:(-1:ℝ)≠0)
theorem true_chart {e u:ℝ}(ep:e<2)(up:1<u):
    rho e u= -exp (2*kap e*tortoise e u) ∧ 2*(kap e)^2*rho e u*coef e u=lapse e u:=by
  have K:0<kap e:=sub_pos.mpr ep
  have R:0<u:=by linarith
  constructor
  · unfold rho smoothWeight tortoise
    rw [show 2*kap e*(log (u-1)/(2*kap e)+regularPart e u)=log (u-1)+2*kap e*regularPart e u by field_simp [K.ne'] <;>ring,
      exp_add,exp_log (sub_pos.mpr up)]
    ring
  · rw [factor_lapse e R]
    unfold rho coef
    field_simp [K.ne',(weight_pos e u).ne'];ring
def nullCoef(e:ℝ)(ep:e<2)(x:ℝ):ℝ:=coef e (radius e ep x)
def warp(e:ℝ)(ep:e<2)(x:ℝ):ℝ:=(radius e ep x)^2
theorem horizon_values {e:ℝ}(ep:e<2):
    nullCoef e ep 0= -1/kap e ∧ warp e ep 0=1 ∧ HasDerivAt (warp e ep) (-2) 0:=by
  have K:0<kap e:=sub_pos.mpr ep
  refine ⟨?_,?_,?_⟩
  · rw [nullCoef,radius_horizon]
    unfold coef
    rw [factor_horizon]
    simp [smoothWeight,regular_at_horizon]
    field_simp [K.ne']
  · simp [warp,radius_horizon]
  · have T:=(radius_jet ep).hasDerivAt.pow 2
    simpa [warp,radius_horizon] using! T
theorem charged_screening_chart {e:ℝ}(ep:e<2):
    3*deriv (warp e ep) 0/(2*nullCoef e ep 0)=3*kap e:=by
  obtain ⟨A,B,D⟩:=horizon_values ep
  rw [A,D.deriv]
  field_simp [(sub_pos.mpr ep).ne']
#print axioms inverse_chart
#print axioms true_chart
#print axioms charged_screening_chart
end AdS5CFT4.Gauge.RNChaos
