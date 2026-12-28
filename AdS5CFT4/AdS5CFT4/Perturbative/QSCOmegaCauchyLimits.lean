import AdS5CFT4.Perturbative.QSCOmegaSpectralMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual real Cauchy limits in the exponential Qω chart.
The compact positive lower endpoint is essential: one
limit goes to infinity, the other is regular at z=0.
Both limits use genuine integrable majorants on the
actual measured real segment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem cauchy_top(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    Tendsto (fun z:ℝ=>cauchy g f (z:ℂ)) atTop (𝓝 0):=by
  let μ:=volume.restrict (cutSegment g)
  have Int:Integrable (densityInExp f) μ:=(expDensity_continuous g G f F).integrableOn_Icc
  have off:∀z:ℝ,cutHi g+1<z→OffCut g (z:ℂ):=by
    intro z H y Y E
    have J:=Complex.ofReal_injective E
    linarith [Y.2]
  have A:Tendsto (fun z:ℝ=>∫y,densityInExp f y/((z:ℂ)-(y:ℂ)) ∂μ)
      atTop (𝓝 (∫_:ℝ,(0:ℂ) ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖densityInExp f y‖)
    · filter_upwards [eventually_gt_atTop (cutHi g+1)] with z Z
      exact (cauchy_integrable g G f F _ (off z Z)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (cutHi g+1)] with z Z
      filter_upwards [ae_restrict_mem (s:=cutSegment g) measurableSet_Icc] with y Y
      have D:1≤z-y:=by linarith [Y.2]
      rw [norm_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      exact div_le_self (norm_nonneg _) D
    · exact Int.norm
    · filter_upwards with y
      have R:Tendsto (fun z:ℝ=>z-y) atTop atTop:=by
        simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-y) tendsto_id
      have H:Tendsto (fun z:ℝ=>((z-y:ℝ)⁻¹:ℂ)) atTop (𝓝 0):=by
        simpa only [Complex.ofReal_zero,Function.comp_def,Complex.ofReal_inv] using (tendsto_inv_atTop_zero.comp R).ofReal
      have B:=H.const_mul (densityInExp f y)
      simpa only [Complex.ofReal_inv,Complex.ofReal_sub,←div_eq_mul_inv,mul_zero] using B
  simpa only [integral_zero,cauchy,μ] using A

set_option backward.isDefEq.respectTransparency true in
theorem cauchy_point_zero(c:ℂ)(y:ℝ)(Y:0<y):
    Tendsto (fun z:ℝ=>c/((z:ℂ)-(y:ℂ))) (𝓝 0) (𝓝 (c/(0-(y:ℂ)))):=by
  have N:((0:ℝ):ℂ)-(y:ℂ)≠0:=by exact_mod_cast (show (0:ℝ)-y≠0 by linarith)
  have D:ContinuousAt (fun z:ℝ=>(z:ℂ)-(y:ℂ)) 0:=by fun_prop
  have A:ContinuousAt (fun _:ℝ=>c) 0:=continuousAt_const
  have H:ContinuousAt (fun z:ℝ=>c/((z:ℂ)-(y:ℂ))) 0:=
    ContinuousAt.div (f:=fun _:ℝ=>c) (g:=fun z:ℝ=>(z:ℂ)-(y:ℂ)) A D N
  simpa only [Complex.ofReal_zero] using H.tendsto

theorem cauchy_zero(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    Tendsto (fun z:ℝ=>cauchy g f (z:ℂ)) (𝓝 0) (𝓝 (cauchy g f 0)):=by
  let μ:=volume.restrict (cutSegment g)
  have Lo:0<cutLo g:=Real.exp_pos _
  have Int:Integrable (densityInExp f) μ:=(expDensity_continuous g G f F).integrableOn_Icc
  have off:∀z:ℝ,z<cutLo g/2→OffCut g (z:ℂ):=by
    intro z H y Y E
    have J:=Complex.ofReal_injective E
    linarith [Y.1]
  have A:Tendsto (fun z:ℝ=>∫y,densityInExp f y/((z:ℂ)-(y:ℂ)) ∂μ)
      (𝓝 0) (𝓝 (∫y,densityInExp f y/(0-(y:ℂ)) ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>2/(cutLo g)*‖densityInExp f y‖)
    · filter_upwards [Iio_mem_nhds (show 0<cutLo g/2 by positivity)] with z Z
      exact (cauchy_integrable g G f F _ (off z Z)).aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds (show 0<cutLo g/2 by positivity)] with z Z
      filter_upwards [ae_restrict_mem (s:=cutSegment g) measurableSet_Icc] with y Y
      have Z':z<cutLo g/2:=Z
      have D:cutLo g/2≤y-z:=by linarith [Y.1]
      have B:0<y-z:=lt_of_lt_of_le (half_pos Lo) D
      rw [norm_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
      rw [show -(z-y)=y-z by ring]
      calc
        _≤‖densityInExp f y‖/(cutLo g/2):=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos Lo) D
        _=_:=by ring
    · exact Int.norm.const_mul _
    · filter_upwards [ae_restrict_mem (s:=cutSegment g) measurableSet_Icc] with y Y
      exact cauchy_point_zero (densityInExp f y) y (lt_of_lt_of_le Lo Y.1)
  simpa only [cauchy,μ] using A

theorem cauchy_zero_exact(g:ℝ)(G:0<g)(f:ℝ→ℂ):
    cauchy g f 0= -(2*(π:ℂ))*(∫v in rapiditySegment g,f v):=by
  rw [actual_cauchy_change g G f 0,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  dsimp only
  have N:(expReal v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp [N]
  ring

#print axioms cauchy_top
#print axioms cauchy_zero
#print axioms cauchy_zero_exact
end AdS5CFT4.Perturbative.QSC.Omega
