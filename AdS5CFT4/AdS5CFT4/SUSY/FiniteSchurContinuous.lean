import AdS5CFT4.SUSY.FiniteSchurRoot
/-! Tracking an isolated nonprotected root across continuous
parameters in an actual continuous complementary spectral chart.
The uniform gap and small-coupling assumptions are explicit;
continuity is a consequence of the checked secular residual
estimate, rather than a branch-selection hypothesis. -/
noncomputable section
open BigOperators Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I]
variable {X:Type*}[TopologicalSpace X]

theorem actual_root_path_continuousAt(a:X→ℝ)(c w:X→I→ℝ)(E:X→ℝ)(g:ℝ)(hg:0<g)(t0:X)
    (ha:ContinuousAt a t0)(hc0:∀i,ContinuousAt (fun t=>c t i) t0)
    (hw0:∀i,ContinuousAt (fun t=>w t i) t0)
    (gap:∀t i,g≤|a t-c t i|)(pos:∀t i,0≤w t i)(small:∀t,∑i,w t i≤g^2/16)
    (root:∀t,E t∈window (a t) g∧E t=secular (a t) (c t) (w t) (E t)):
    ContinuousAt E t0:=by
  let x0:=E t0
  let residual: X→ℝ:=fun t=>x0-secular (a t) (c t) (w t) x0
  have r0:residual t0=0:=sub_eq_zero.mpr (root t0).2
  have Hr:ContinuousAt residual t0:=by
    unfold residual secular shift
    apply continuousAt_const.sub
    apply ha.add
    apply tendsto_finsetSum
    intro i _
    exact (hw0 i).div (continuousAt_const.sub (hc0 i))
      (gap_denominator_ne (a t0) g x0 (c t0 i) hg (gap t0 i) (root t0).1)
  have Hx:|x0-a t0|≤g/8:=actual_root_interior _ _ _ hg _ _ (gap t0) (pos t0) (small t0) (root t0).1 (root t0).2
  have Ha:∀ᶠ t in 𝓝 t0,|a t-a t0|<g/8:=by
    have H:=Metric.tendsto_nhds.mp ha (g/8) (by positivity)
    simpa only [Real.dist_eq] using H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have Hres:∀ᶠ t in 𝓝 t0,|residual t|<ε/2:=by
    have H:=Metric.tendsto_nhds.mp Hr (ε/2) (by positivity)
    simpa only [r0,Real.dist_eq,sub_zero] using H
  filter_upwards [Ha,Hres] with t hAt hRt
  have B:|x0-a t|≤g/2:=by
    have H:=abs_sub_le x0 (a t0) (a t)
    rw [abs_sub_comm (a t0) (a t)] at H
    linarith
  have Win:x0∈window (a t) g:=by
    obtain ⟨h1,h2⟩:=abs_le.mp B
    exact ⟨by linarith,by linarith⟩
  have K:=actual_root_residual (a t) g (E t) x0 hg (c t) (w t)
    (gap t) (pos t) (small t) (root t).1 Win (root t).2
  change |x0-E t|≤(4/3:ℝ)*|residual t| at K
  rw [Real.dist_eq,abs_sub_comm (E t) (E t0)]
  exact lt_of_le_of_lt K (by linarith)

theorem actual_continuous_root_path(a:X→ℝ)(c w:X→I→ℝ)(g:ℝ)(hg:0<g)
    (ha:Continuous a)(hc:∀i,Continuous (fun t=>c t i))(hw:∀i,Continuous (fun t=>w t i))
    (gap:∀t i,g≤|a t-c t i|)(pos:∀t i,0≤w t i)(small:∀t,∑i,w t i≤g^2/16):
    ∃E:X→ℝ,Continuous E∧∀t,E t∈window (a t) g∧E t=secular (a t) (c t) (w t) (E t):=by
  have H(t:X):∃x:ℝ,x∈window (a t) g∧x=secular (a t) (c t) (w t) x:=
    (actual_unique_secular_root (a t) g hg (c t) (w t) (gap t) (pos t) (small t)).exists
  choose E HE using H
  refine ⟨E,continuous_iff_continuousAt.mpr ?_,HE⟩
  intro t
  exact actual_root_path_continuousAt a c w E g hg t ha.continuousAt
    (fun i=>(hc i).continuousAt) (fun i=>(hw i).continuousAt) gap pos small HE

#print axioms actual_root_path_continuousAt
#print axioms actual_continuous_root_path
end AdS5CFT4.SUSY.FiniteSchur
