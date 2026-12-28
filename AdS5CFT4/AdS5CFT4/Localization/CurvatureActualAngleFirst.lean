import AdS5CFT4.Localization.CurvatureAngleVanishing
import AdS5CFT4.Localization.CurvatureNotebookAnglePolyBind
/-! The physical order of limits for the ancillary-normalized
source: angle→0 at every fixed positive coupling, then g→0.
Actual all-mode angular jets and their two measured vanishing
lower orders give the limit. The weak coefficient is fixed
by joint continuity of the measured second coefficient,
not an interchange of the earlier fixed-angle weak limit. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2 circle2_support)

def sourceCurvature(g:ℝ):ℂ:=(-I/2)*(g:ℂ)^4*(∫p,(angularJet g).c p ∂circle2)
def normalizedCurvature(g:ℝ):ℂ:=(-I/2)*(∫p,(angularJet g).c p ∂circle2)

lemma angle_scale_limit(g:ℝ)(G:0<g):
    Tendsto (fun φ:ℝ=>g*φ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)).const_mul g
  · filter_upwards [self_mem_nhdsWithin] with φ H
    exact mul_pos G H

theorem actual_angle_first(g:ℝ)(G:0<g):
    Tendsto (fun φ:ℝ=>actualNBIntegral g φ/(φ:ℂ)^2) (𝓝[>] (0:ℝ))
      (𝓝 (sourceCurvature g)):=by
  have H:=actual_second_limit (angularExpansion g G) (by positivity:0<g/2)
    (angular_constant_zero g G) (angular_linear_zero g G)
  have L: Tendsto (fun φ:ℝ=>(-I/2)*(g:ℂ)^4*((∫p,angularDensity g (g*φ) p ∂circle2)/
      ((g*φ:ℝ):ℂ)^2)) (𝓝[>] (0:ℝ)) (𝓝 (sourceCurvature g)):=
    ((H.comp (angle_scale_limit g G)).const_mul ((-I/2)*(g:ℂ)^4))
  let r:=min 1 (1/(8*g))
  have R:0<r:=lt_min (by norm_num) (by positivity)
  apply L.congr'
  filter_upwards [near_radius R,self_mem_nhdsWithin] with φ B P
  have φpos:0<φ:=P
  have φ1:φ≤1:=B.2.trans (min_le_left _ _)
  have Q:8*g*φ≤1:=by
    have V:=B.2.trans (min_le_right (1:ℝ) (1/(8*g)))
    have W:=mul_le_mul_of_nonneg_left V (show 0≤8*g by positivity)
    have E:8*g*(1/(8*g))=1:=by field_simp
    rwa [E] at W
  rw [actual_angular_NB g φ G φpos φ1 Q]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Complex.ofReal_ne_zero.mpr φpos.ne'] <;> ring

lemma normalized_exact(g:ℝ)(G:g≠0):sourceCurvature g/(g:ℂ)^4=normalizedCurvature g:=by
  unfold sourceCurvature normalizedCurvature
  field_simp [Complex.ofReal_ne_zero.mpr G] <;> ring

-- The joint physical coefficient functions are continuous in
-- g and the actual circle, so dominated convergence is on the
-- same compact product circle, now with g→0 AFTER angle→0.
attribute [local irreducible] angularJet

theorem physical_coefficient_limit:
    Tendsto (fun g:ℝ=>∫p,(angularJet g).c p ∂circle2) (𝓝[>] (0:ℝ))
      (𝓝 (∫p,(angularJet 0).c p ∂circle2)):=by
  have F:Continuous (fun q:ℝ×Point=>(angularJet q.1).c q.2):=angularJet_cont.c
  have K:IsCompact (compactDomain 1):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have B:ContinuousOn (fun q:ℝ×Point=>‖(angularJet q.1).c q.2‖) (compactDomain 1):=F.norm.continuousOn
  obtain ⟨M,Q⟩:=(K.image_of_continuousOn B).bddAbove
  have Bnd(q:T)(P:q∈compactDomain 1):‖(angularJet q.1).c q.2‖≤M:=
    Q (mem_image_of_mem (fun w:T=>‖(angularJet w.1).c w.2‖) P)
  have RC(g:ℝ):Continuous (fun p:Point=>(angularJet g).c p):=by
    have J:Continuous (fun p:Point=>(g,p)):=continuous_const.prodMk continuous_id
    exact F.comp J
  have GC(p:Point):Continuous (fun g:ℝ=>(angularJet g).c p):=by
    have J:Continuous (fun g:ℝ=>(g,p)):=continuous_id.prodMk continuous_const
    exact F.comp J
  apply tendsto_integral_filter_of_dominated_convergence (μ:=circle2) (bound:=fun _=>M)
  · exact Eventually.of_forall (fun g=>(RC g).aestronglyMeasurable)
  · filter_upwards [near_radius (by norm_num:0<(1:ℝ))] with g G
    filter_upwards [circle2_support] with p P
    exact Bnd (g,p) ⟨G,P⟩
  · unfold circle2;exact integrable_const _
  · exact Eventually.of_forall (fun p=>(GC p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem true_angle_first_weak:
    Tendsto (fun g:ℝ=>sourceCurvature g/(g:ℂ)^4) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have H:=physical_coefficient_limit.const_mul (-I/2)
  rw [AdS5CFT4.Localization.CurvatureNotebookAnglePoly.actual_angular_weak_coefficient] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  exact (normalized_exact g (show 0<g from G).ne').symm

#print axioms actual_angle_first
#print axioms true_angle_first_weak
end AdS5CFT4.Localization.CurvatureNotebookBessel
