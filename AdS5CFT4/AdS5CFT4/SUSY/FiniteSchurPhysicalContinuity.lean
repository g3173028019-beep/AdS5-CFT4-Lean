import AdS5CFT4.SUSY.FiniteSchurSpectralResidual
import AdS5CFT4.SUSY.FiniteSchurPerturbationBound
/-! Continuity of the actual isolated eigenvalue in the ORIGINAL
finite Hermitian physical frame. No continuity of complementary
eigenbasis/eigenvalues, or of the selected eigenvectors, is assumed.
The measured gap/coupling conditions are pointwise, uniform g. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
variable {X:Type*}[TopologicalSpace X]

theorem actual_hermitian_continuous_branch(H:X→HMat I)(hH:∀t,(H t).IsHermitian)(g:ℝ)(hg:0<g)
    (hc:∀t i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|)
    (hB:∀t,∑i,couplingWeight (measuredCoupling (H t) (hH t)) i≤g^2/16)
    (cont:∀i j,Continuous (fun t=>H t i j)):
    ∃E:X→ℝ,Continuous E∧∀t,∃v:Option I→ℂ,E t∈window (seedEnergy (H t)) g∧
      normVecSq v=1∧H t *ᵥ v=(E t:ℂ) • v∧49/53≤Complex.normSq (v none)∧
      ∀y:ℝ,y∈window (seedEnergy (H t)) g→∀u:Option I→ℂ,u≠0→
        H t *ᵥ u=(y:ℂ) • u→y=E t∧∃k:ℂ,u=k • v:=by
  have ExistsAt(t:X):=actual_finite_hermitian_isolation (H t) (hH t) g hg (hc t) (hB t)
  choose E v spec using ExistsAt
  refine ⟨E,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro t0
    obtain ⟨e,he,track⟩:=actual_isolated_residual_tracking (H t0) (hH t0) g hg (hc t0) (hB t0)
    have E0:E t0=e:=by
      by_contra K
      have A:0 < |E t0-e|:=abs_pos.mpr (sub_ne_zero.mpr K)
      let δ:=min (g/4) (|E t0-e|/2)
      have hδ:0<δ:=lt_min (by positivity) (by positivity)
      have hδg:δ≤g/4:=min_le_left _ _
      have hδA:δ≤|E t0-e|/2:=min_le_right _ _
      have R:normVecSq (H t0 *ᵥ v t0-(E t0:ℂ) • v t0)=0:=by
        rw [(spec t0).2.2.2.1,sub_self]
        simp [normVecSq]
      have J:=track (E t0) δ hδ hδg (le_trans (spec t0).2.1 (by linarith)) (v t0)
        (spec t0).2.2.1 (by rw [R];positivity)
      linarith
    have hA:ContinuousAt (fun t=>seedEnergy (H t)) t0:=Complex.continuous_re.continuousAt.comp (cont none none).continuousAt
    have closeA:∀ᶠ t in 𝓝 t0,|seedEnergy (H t)-seedEnergy (H t0)|<g/8:=by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hA (g/8) (by positivity)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η:=min (ε/2) (g/4)
    have hη:0<η:=lt_min (by positivity) (by positivity)
    have hηg:η≤g/4:=min_le_right _ _
    have hηε:η≤ε/2:=min_le_left _ _
    let δ:=η/(2*(Fintype.card (Option I):ℝ)^2)
    have hδ:0<δ:=by
      have J:0<(Fintype.card (Option I):ℝ):=by exact_mod_cast Fintype.card_pos_iff.mpr ⟨none⟩
      dsimp [δ];positivity
    have closeH:∀ᶠ t in 𝓝 t0,∀i j,‖H t0 i j-H t i j‖≤δ:=by
      apply eventually_all.2;intro i
      apply eventually_all.2;intro j
      have C:ContinuousAt (fun t=>H t i j) t0:=(cont i j).continuousAt
      have J:=Metric.tendsto_nhds.mp C δ hδ
      filter_upwards [J] with t ht
      rw [dist_eq_norm,norm_sub_rev] at ht
      exact ht.le
    filter_upwards [closeA,closeH] with t ha hb
    have closeE:|E t-seedEnergy (H t0)|≤g/4:=by
      have J:=abs_sub_le (E t) (seedEnergy (H t)) (seedEnergy (H t0))
      linarith [(spec t).2.1]
    have R:=actual_entry_small_residual (H t0) (H t) (v t) (spec t).2.2.1 (E t) η hη (spec t).2.2.2.1 hb
    have J:=track (E t) η hη hηg closeE (v t) (spec t).2.2.1 R
    rw [←E0] at J
    rw [Real.dist_eq]
    linarith
  · intro t
    exact ⟨v t,(spec t).1,(spec t).2.2.1,(spec t).2.2.2.1,(spec t).2.2.2.2.1,(spec t).2.2.2.2.2⟩

#print axioms actual_hermitian_continuous_branch
end AdS5CFT4.SUSY.FiniteSchur
