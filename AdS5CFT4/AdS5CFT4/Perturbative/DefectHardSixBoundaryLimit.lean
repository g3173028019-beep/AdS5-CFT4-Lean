import AdS5CFT4.Perturbative.DefectHardSixRadialDensity
import AdS5CFT4.Perturbative.DefectCorrelatorKonishiPair

/-! Actual near-boundary limit of the original non-contact radial
position propagator at equal tangential coordinates. DCT uses the
previous global exponential bound on 0<a<b/2, not an interchange
of small a and unregulated inverse-power expansions. The resulting
selected cross two-point has the expected defect Δ=4 contribution.
The field-theory propagator normalization gYM²/2 and angular
measure 4π/(2π)³ are the source conventions in 1705.08679 §2.1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator.HardSix
open Real Set Filter MeasureTheory
open scoped Topology

theorem scaledDensity_pointwise(b p:ℝ):
    Tendsto (fun a=>scaledDensity a b p) (𝓝[>] 0) (𝓝 (tailDensity b b p/15)):=by
  have U:Tendsto (fun a:ℝ=>p*a) (𝓝[>] 0) (𝓝 0):=by
    have H:Continuous (fun a:ℝ=>p*a):=by fun_prop
    simpa using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have V:=((regularIntegral_cont.continuousAt (x:=(0:ℝ))).tendsto.comp U)
  rw [regularIntegral_zero] at V
  have W: Tendsto (fun a=>tailDensity b b p*regularIntegral (p*a)/16)
      (𝓝[>] 0) (𝓝 (tailDensity b b p*(16/15)/16)):=(V.const_mul _).div_const _
  unfold scaledDensity
  convert W using 1
  ring

theorem uniform_density_dom(a b p:ℝ)(A:0<a)(H:a<b/2)(B:0<b)(P:0<p):
    ‖scaledDensity a b p‖≤tailDensity b (b/2) p/15:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (scaledDensity_nonneg a b p A.le B P.le)]
  refine (scaled_density_dom a b p A.le B P.le).trans ?_
  unfold tailDensity
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (radialPoly_nonneg b p B P.le)
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right H.le P.le]

theorem scaled_integral_limit(b:ℝ)(B:0<b):
    Tendsto (fun a=>∫p in Ioi 0,scaledDensity a b p) (𝓝[>] 0)
      (𝓝 (∫p in Ioi 0,tailDensity b b p/15)):=by
  change Tendsto (fun a=>∫p,scaledDensity a b p ∂volume.restrict (Ioi 0)) (𝓝[>] 0)
      (𝓝 (∫p,tailDensity b b p/15 ∂volume.restrict (Ioi 0)))
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun p=>tailDensity b (b/2) p/15)
  · exact Filter.Eventually.of_forall (fun a=>(scaledDensity_cont a b).aestronglyMeasurable)
  · filter_upwards [(eventually_lt_nhds (show (0:ℝ)<b/2 by positivity)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a A H
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
    exact uniform_density_dom a b p H A B P
  · exact (tail_integral b (b/2) B (by positivity)).1.div_const 15
  · exact ae_of_all _ (scaledDensity_pointwise b)

theorem actual_boundary_radial(b:ℝ)(B:0<b):
    Tendsto (fun a=>radialPeriod a b/a^3) (𝓝[>] 0) (𝓝 (16/(5*b^5))):=by
  have H:=scaled_integral_limit b B
  rw [integral_div,(tail_integral b b B B).2] at H
  have E:(24/b^5+18/(b*b^4)+6/(b^2*b^3))/15=16/(5*b^5):=by
    field_simp [B.ne'] <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [(eventually_lt_nhds B).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a A P
  exact (actual_radial_scale a b P A).symm

def positionPropagator(gYM a b:ℝ):ℝ:=gYM^2/(4*π^2)*radialPeriod a b

theorem physical_boundary(gYM b:ℝ)(B:0<b):
    Tendsto (fun a=>positionPropagator gYM a b/a^3) (𝓝[>] 0)
      (𝓝 (4*gYM^2/(5*π^2*b^5))):=by
  have H:=(actual_boundary_radial b B).const_mul (gYM^2/(4*π^2))
  convert H using 1
  · funext a;unfold positionPropagator;ring
  · field_simp [pi_ne_zero,B.ne'] <;>ring

def physicalPair(k:ℕ)(gYM a b:ℝ):ℂ:=
  DefectCorrelator.mixedPair k 0 (positionPropagator gYM a b:ℂ) a b

theorem actual_pair_boundary(k:ℕ)(K:2≤k)(gYM b:ℝ)(B:0<b):
    Tendsto (fun a=>physicalPair k gYM a b) (𝓝[>] 0)
      (𝓝 ((4*gYM^2*(k:ℝ)*((k:ℝ)^2-1)/(15*π^2*b^6):ℝ):ℂ)):=by
  have H:=physical_boundary gYM b B
  have C: Tendsto (fun a=>((positionPropagator gYM a b/a^3:ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 ((4*gYM^2/(5*π^2*b^5):ℝ):ℂ)):=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp H)
  have T:=C.mul_const ((k:ℂ)*((k:ℂ)^2-1)/(3*(b:ℂ)))
  have E:((4*gYM^2/(5*π^2*b^5):ℝ):ℂ)*((k:ℂ)*((k:ℂ)^2-1)/(3*(b:ℂ)))=
      ((4*gYM^2*(k:ℝ)*((k:ℝ)^2-1)/(15*π^2*b^6):ℝ):ℂ):=by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr B.ne',Complex.ofReal_ne_zero.mpr pi_ne_zero]
    <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a A
  have A0:0<a:=A
  unfold physicalPair
  rw [DefectCorrelator.actual_mixed_pair k K 0 _ a b A0.ne' B.ne']
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr A0.ne',Complex.ofReal_ne_zero.mpr B.ne']
  <;>ring

#print axioms actual_boundary_radial
#print axioms physical_boundary
#print axioms actual_pair_boundary
end AdS5CFT4.Perturbative.DefectCorrelator.HardSix
