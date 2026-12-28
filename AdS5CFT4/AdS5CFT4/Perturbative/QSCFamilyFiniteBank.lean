import AdS5CFT4.Perturbative.QSCFamilyFiniteRoot

/-! Actual normalized finite mixed-Q transfer converges uniformly
on both physical cut banks including the actual branch endpoints.
The same finite-height approximants as the compact family are used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.bankFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(b:Bool)(p:E):ℝ→Vec4:=
  analyticCutQRaw g (T.f p) (B.normalizedUpperFinite n p) b

theorem BuiltAnalyticTrials.bankFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)(b:Bool):
    TendstoUniformlyOn (fun n (q:E × ℝ)=>B.bankFinite g n b q.1 q.2)
      (fun q:E × ℝ=>B.bankQ g b q.1 q.2) atTop (univ ×ˢ Icc (-2*g) (2*g)):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  let V:Set (E × ℂ):=univ ×ˢ unitRootCircle
  have VC:IsCompact V:=isCompact_univ.prod (isCompact_sphere _ _)
  have VU:V⊆univ ×ˢ analyticRootDomain g T.radius:=
    fun q Q=>⟨mem_univ _,unitCircle_domain g T.radius G T.radiusOne Q.2⟩
  let m:E × ℝ→E × ℂ:=fun q=>(q.1,bankRoot g b q.2)
  have MT:MapsTo m K V:=by
    intro q Q
    have R:=upperRoot_closed_norm g q.2 G (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩)
    refine ⟨mem_univ _,?_⟩
    cases b <;>simp [m,bankRoot,unitRootCircle,mem_sphere_iff_norm,R,norm_inv]
  have H: TendstoUniformlyOn (fun n (q:E × ℝ)=>B.rootFinite g n q.1 (bankRoot g b q.2))
      (fun q:E × ℝ=>B.normalizedRoot g q.1 (bankRoot g b q.2)) atTop K:=
    ((B.rootFinite_uniform g V VC VU).comp m).mono MT
  have L(n:ℕ)(q:E × ℝ)(Q:q∈K):B.rootFinite g n q.1 (bankRoot g b q.2)=B.bankFinite g n b q.1 q.2:=
    analytic_rootQ_closed_bank g G (T.f q.1) (B.normalizedUpperFinite n q.1) q.2
      (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩) b
  have R(q:E × ℝ)(Q:q∈K):B.normalizedRoot g q.1 (bankRoot g b q.2)=B.bankQ g b q.1 q.2:=
    analytic_rootQ_closed_bank g G (T.f q.1) (B.normalizedTrial q.1).mixed.Q q.2
      (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩) b
  exact (H.congr (Eventually.of_forall L)).congr_right R

#print axioms BuiltAnalyticTrials.bankFinite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
