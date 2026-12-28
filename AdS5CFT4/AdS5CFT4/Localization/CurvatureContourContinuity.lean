import AdS5CFT4.Localization.CurvatureContourPulled
import AdS5CFT4.Localization.CurvatureContourGamma
import AdS5CFT4.Localization.CurvatureContourComponentContinuity
/-! Joint continuity of the true normalized pulled source with
Gamma logarithmic derivative, including g=0. With the literal
cut-contour factors cancelled, compactness gives an actual DCT
for the weak-coupling integrated leading term. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.SchurGas
open AdS5CFT4.Localization.CuspLaurent

def domain:Set (ℝ×(ℝ×ℝ)):=Icc (-radius) radius ×ˢ univ
def compactDomain:Set (ℝ×(ℝ×ℝ)):=Icc (-radius) radius ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
def realU(g t:ℝ):ℝ:=2*g*Real.cos (2*Real.pi*t)
def measuredDensity(g:ℝ)(p:ℝ×ℝ):ℂ:=
  gammaKernel (realU g p.1-realU g p.2)*normDensity g p

abbrev Triple:=ℝ×(ℝ×ℝ)

theorem actual_norm_cont:ContinuousOn (fun p:ℝ×(ℝ×ℝ)=>normDensity p.1 p.2) domain:=by
  let s:=domain
  let gx:Triple→ℂ:=fun p=>p.1
  let X:Triple→ℂ:=fun p=>z p.2.1
  let Y:Triple→ℂ:=fun p=>z p.2.2
  let U:Triple→ℂ:=fun p=>w p.2.1
  let V:Triple→ℂ:=fun p=>w p.2.2
  let B1:Triple→ℂ:=fun p=>b1 p.1
  let B2:Triple→ℂ:=fun p=>b2 p.1
  let Hx:Triple→ℂ:=fun p=>hN p.1 p.2.1
  let Hy:Triple→ℂ:=fun p=>hN p.1 p.2.2
  let Sx:Triple→ℂ:=fun p=>s0N (p.1,p.2.1)
  let Sy:Triple→ℂ:=fun p=>s0N (p.1,p.2.2)
  let Tx:Triple→ℂ:=fun p=>s1N (p.1,p.2.1)
  let Ty:Triple→ℂ:=fun p=>s1N (p.1,p.2.2)
  have G:ContinuousOn gx s:=(Complex.continuous_ofReal.comp (continuous_fst : Continuous (Prod.fst : Triple→ℝ))).continuousOn
  have CX:ContinuousOn X s:=(z_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
  have CY:ContinuousOn Y s:=(z_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  have CU:ContinuousOn U s:=(w_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
  have CV:ContinuousOn V s:=(w_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  have CB:ContinuousOn (fun p=>(B1 p)⁻¹) s:=
    (b1_cont.comp continuous_fst).continuousOn.inv₀ (fun p _=>b1_ne p.1)
  have CB2:ContinuousOn B2 s:=(b2_cont.comp continuous_fst).continuousOn
  have CHx:ContinuousOn Hx s:=(hN_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
  have CHy:ContinuousOn Hy s:=(hN_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
  have CSx:ContinuousOn Sx s:=
    s0_cont.comp (show ContinuousOn (fun p:Triple=>(p.1,p.2.1)) s from (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
      (fun p P=>⟨P.1,mem_univ _⟩)
  have CSy:ContinuousOn Sy s:=
    s0_cont.comp (show ContinuousOn (fun p:Triple=>(p.1,p.2.2)) s from (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn)
      (fun p P=>⟨P.1,mem_univ _⟩)
  have CTx:ContinuousOn Tx s:=
    s1_cont.comp (show ContinuousOn (fun p:Triple=>(p.1,p.2.1)) s from (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
      (fun p P=>⟨P.1,mem_univ _⟩)
  have CTy:ContinuousOn Ty s:=
    s1_cont.comp (show ContinuousOn (fun p:Triple=>(p.1,p.2.2)) s from (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn)
      (fun p P=>⟨P.1,mem_univ _⟩)
  have R:=regular_cont_inputs G CX CY CU CV CB CHx CHy CSx CSy CTx CTy
  have PX:=poleX_cont_inputs G CX CY CU CV CB CB2 CHy CSx CSy CTx CTy
  have PY:=poleY_cont_inputs G CX CY CU CV CB CB2 CHy CSy CTy
  have Jx:ContinuousOn (fun p:Triple=>jac p.2.1) s:=(jac_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
  have Jy:ContinuousOn (fun p:Triple=>jac p.2.2) s:=(jac_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  have Ix:ContinuousOn (fun p:Triple=>zinv p.2.1) s:=(zinv_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
  have Iy:ContinuousOn (fun p:Triple=>zinv p.2.2) s:=(zinv_cont.comp (continuous_snd.comp continuous_snd)).continuousOn
  exact (((Jx.mul Jy).mul R).add ((Ix.mul Jy).mul PX)).add ((Jx.mul Iy).mul PY)

theorem actual_measured_cont:ContinuousOn (fun p:ℝ×(ℝ×ℝ)=>measuredDensity p.1 p.2) domain:=by
  unfold measuredDensity
  have C:Continuous (fun p:ℝ×(ℝ×ℝ)=>realU p.1 p.2.1-realU p.1 p.2.2):=by unfold realU;fun_prop
  exact (gammaKernel_cont.comp C).continuousOn.mul actual_norm_cont

attribute [local irreducible] measuredDensity

lemma compact_cont:ContinuousOn (fun p:ℝ×(ℝ×ℝ)=>measuredDensity p.1 p.2) compactDomain:=
  actual_measured_cont.mono (fun p P=>⟨P.1,mem_univ _⟩)

lemma compact_bound:∃ M:ℝ,∀p∈compactDomain,‖measuredDensity p.1 p.2‖ ≤ M:=by
  have C:ContinuousOn (fun p:ℝ×(ℝ×ℝ)=>‖measuredDensity p.1 p.2‖) compactDomain:=compact_cont.norm
  have K:IsCompact compactDomain:=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,H⟩:=(K.image_of_continuousOn C).bddAbove
  exact ⟨M,fun p P=>H (Set.mem_image_of_mem _ P)⟩

lemma circle2_support:∀ᵐ p ∂circle2,p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1:=by
  unfold circle2 circle
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ioc)] with p P
  exact ⟨Ioc_subset_Icc_self P.1,Ioc_subset_Icc_self P.2⟩

lemma near_radius:∀ᶠ g:ℝ in 𝓝[>] (0:ℝ),g∈Icc (-radius) radius:=by
  exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr radius_pos) radius_pos)

lemma slice_cont(g:ℝ)(G:g∈Icc (-radius) radius):Continuous (measuredDensity g):=by
  have M:Continuous (fun p:ℝ×ℝ=>(g,p)):=continuous_const.prodMk continuous_id
  have C:=ContinuousOn.comp' (g:=fun p:Triple=>measuredDensity p.1 p.2)
    (f:=fun p:ℝ×ℝ=>(g,p)) (s:=univ) actual_measured_cont
    M.continuousOn (fun p _=>⟨G,mem_univ _⟩)

  exact continuousOn_univ.mp C

lemma point_zero_cont(p:ℝ×ℝ):ContinuousAt (fun g:ℝ=>measuredDensity g p) 0:=by
  have M:Continuous (fun g:ℝ=>(g,p)):=continuous_id.prodMk continuous_const
  have C:=ContinuousOn.comp' (g:=fun q:Triple=>measuredDensity q.1 q.2)
    (f:=fun g:ℝ=>(g,p)) (s:=Icc (-radius) radius) actual_measured_cont
    M.continuousOn (fun g G=>⟨G,mem_univ _⟩)

  exact (C 0 ⟨(neg_lt_zero.mpr radius_pos).le,radius_pos.le⟩).continuousAt
    (Icc_mem_nhds (neg_lt_zero.mpr radius_pos) radius_pos)

theorem actual_measured_limit:
    Tendsto (fun g:ℝ=>∫p,measuredDensity g p ∂circle2) (𝓝[>] (0:ℝ))
      (𝓝 (∫p,measuredDensity 0 p ∂circle2)):=by
  obtain ⟨M,H⟩:=compact_bound
  apply tendsto_integral_filter_of_dominated_convergence (μ:=circle2) (bound:=fun _=>M)
  · filter_upwards [near_radius] with g G
    exact (slice_cont g G).aestronglyMeasurable
  · filter_upwards [near_radius] with g G
    filter_upwards [circle2_support] with p P
    exact H (g,p) ⟨G,P⟩
  · unfold circle2
    exact integrable_const _
  · exact Eventually.of_forall (fun p=>(point_zero_cont p).tendsto.mono_left nhdsWithin_le_nhds)

#print axioms actual_norm_cont
#print axioms actual_measured_limit
end AdS5CFT4.Localization.CurvatureContour
