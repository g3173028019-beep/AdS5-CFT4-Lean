import AdS5CFT4.SUSY.FiniteSchurLocalState
/-! A real coupling interval inside the genuine open spectral
neighborhood. Saturation at its endpoints is solely a continuous
extension device; no differentiability at its artificial
endpoints is asserted. -/
noncomputable section
open BigOperators Matrix Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def clampAt(a δ t:ℝ):ℝ:=max (a-δ) (min (a+δ) t)

lemma clampAt_mem(a δ t:ℝ)(hδ:0≤δ):clampAt a δ t∈Icc (a-δ) (a+δ):=by
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clampAt_id(a δ t:ℝ)(h:t∈Icc (a-δ) (a+δ)):clampAt a δ t=t:=by
  unfold clampAt
  rw [min_eq_right h.2,max_eq_right h.1]

lemma clampAt_continuous(a δ:ℝ):Continuous (clampAt a δ):=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampAt_eventually_id(a δ t:ℝ)(h:t∈Ioo (a-δ) (a+δ)):
    clampAt a δ=ᶠ[𝓝 t] id:=by
  filter_upwards [isOpen_Ioo.mem_nhds h] with u hu
  exact clampAt_id a δ u ⟨hu.1.le,hu.2.le⟩

theorem actual_local_interval(H:ℝ→HMat I)(hH:∀t,(H t).IsHermitian)(t₀ g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (Z:∀i,H t₀ (some i) none=0)(cont:∀i j,Continuous (fun t=>H t i j)):
    ∃δ:ℝ,0<δ∧∀t∈Icc (t₀-δ) (t₀+δ),
      (∀i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|)∧
      (∑i,couplingWeight (measuredCoupling (H t) (hH t)) i)≤g^2/16:=by
  let S:={t:ℝ|(∀i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|)∧
      (∑i,couplingWeight (measuredCoupling (H t) (hH t)) i)≤g^2/16}
  have J:S∈𝓝 t₀:=(actual_local_gap H hH t₀ g hg G cont).and
    (actual_local_small_coupling H hH t₀ g hg Z cont)
  obtain ⟨ε,hε,sub⟩:=Metric.mem_nhds_iff.mp J
  refine ⟨ε/2,by positivity,?_⟩
  intro t ht
  apply sub
  rw [Metric.mem_ball,Real.dist_eq]
  have A:|t-t₀|≤ε/2:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  linarith

#print axioms actual_local_interval
#print axioms clampAt_eventually_id
end AdS5CFT4.SUSY.FiniteSchur
