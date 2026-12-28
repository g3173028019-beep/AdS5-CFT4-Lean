import AdS5CFT4.SUSY.FiniteSchurLocalInterval
import AdS5CFT4.SUSY.FiniteSchurMarginalPath
/-! Actual real marginal trajectory locally around a single
physically normalized simple seed. The unknown uniform gap
along the trajectory is not postulated. Existence, state
differentiability and physical FH derivative follow within a
nonzero interval. The artificially saturated exterior is
used only to keep ordinary real derivative statements. -/
noncomputable section
open BigOperators Matrix Filter Set Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_local_marginal_path(H C:ℝ→HMat I)(hH:∀t,(H t).IsHermitian)(t₀ g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (Z:∀i,H t₀ (some i) none=0)
    (dH:∀t i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t):
    ∃δ:ℝ,0<δ∧∃E:ℝ→ℝ,∃v:ℝ→Option I→ℂ,Continuous E∧Continuous v∧
      E t₀=seedEnergy (H t₀)∧v t₀=pureSeed∧∀t∈Ioo (t₀-δ) (t₀+δ),
      E t∈window (seedEnergy (H t)) g∧normVecSq (v t)=1∧
      H t *ᵥ v t=(E t:ℂ) • v t∧49/53≤Complex.normSq (v t none)∧
      0<(v t none).re∧(v t none).im=0∧
      HasDerivAt E (-(2*π^2)*(mixedRead (v t) (C t) (v t)).re) t∧
      ∀i,DifferentiableAt ℝ (fun u=>v u i) t:=by
  have cH(i j:Option I):Continuous (fun t=>H t i j):=
    continuous_iff_continuousAt.mpr fun t=>(dH t i j).continuousAt
  obtain ⟨δ,hδ,U⟩:=actual_local_interval H hH t₀ g hg G Z cH
  let A:=fun t=>H (clampAt t₀ δ t)
  let hA:=fun t=>hH (clampAt t₀ δ t)
  have cont(i j:Option I):Continuous (fun t=>A t i j):=(cH i j).comp (clampAt_continuous t₀ δ)
  have gap(t:ℝ):∀i,g≤|seedEnergy (A t)-compE (A t) (hA t) i|:=
    (U _ (clampAt_mem t₀ δ t hδ.le)).1
  have coupling(t:ℝ):(∑i,couplingWeight (measuredCoupling (A t) (hA t)) i)≤g^2/16:=
    (U _ (clampAt_mem t₀ δ t hδ.le)).2
  obtain ⟨E,cE,ex⟩:=actual_hermitian_continuous_branch A hA g hg gap coupling cont
  choose w hw using ex
  have avoid(t:ℝ):∀i,E t≠compE (A t) (hA t) i:=selected_resolvent_gap _ _ _ g hg (gap t) (hw t).1
  have det(t:ℝ):(resolvent (A t) (E t)).det≠0:=actual_resolvent_det _ _ _ (avoid t)
  let v:=fun t=>seedUnit (A t) (E t)
  have cv:Continuous v:=continuous_seedUnit A E cont cE det
  have hn(t:ℝ):normVecSq (v t)=1:=seedUnit_norm _ _
  have he(t:ℝ):A t *ᵥ v t=(E t:ℂ) • v t∧
      Complex.normSq (v t none)=Complex.normSq (w t none):=
    actual_seedUnit_read _ _ _ (avoid t) (w t) (hw t).2.1 (hw t).2.2.1
  have h0: t₀∈Icc (t₀-δ) (t₀+δ):=⟨by linarith,by linarith⟩
  have eq0:A t₀=H t₀:=by simp only [A,clampAt_id _ _ _ h0]
  have Z0:∀i,A t₀ (some i) none=0:=by rw [eq0];exact Z
  have ph0:=seedUnit_phase (A t₀) (E t₀)
  obtain ⟨E0,V0⟩:=actual_initial_seed (A t₀) (hA t₀) (E t₀) (avoid t₀) Z0 (v t₀)
    (hn t₀) ph0.1 ph0.2 (he t₀).1
  rw [eq0] at E0
  refine ⟨δ,hδ,E,v,cE,cv,E0,V0,?_⟩
  intro t ht
  have eqt:A t=H t:=by simp only [A,clampAt_id t₀ δ t ⟨ht.1.le,ht.2.le⟩]
  have dA(i j:Option I):HasDerivAt (fun u=>A u i j) (marginalMatrix (C t) i j) t:=by
    apply (dH t i j).congr_of_eventuallyEq
    filter_upwards [clampAt_eventually_id t₀ δ t ht] with u hu
    change H (clampAt t₀ δ u) i j=H u i j
    rw [hu]
    rfl
  have read:=he t
  have W:49/53≤Complex.normSq (v t none):=read.2.symm ▸ (hw t).2.2.2.1
  have ph:=seedUnit_phase (A t) (E t)
  have Wt:= (hw t).1
  rw [eqt] at Wt
  have eig:=read.1
  rw [eqt] at eig
  refine ⟨Wt,hn t,eig,W,ph.1,ph.2,?_,?_⟩
  · have J:=actual_real_FH_from_cont_state A E v t (marginalMatrix (C t)) (hA t)
      (fun u=>(he u).1) (hn t) cv.continuousAt dA
    rwa [actual_marginal_expectation] at J
  · intro i
    have J:=actual_FH_from_cont_state A E v t (marginalMatrix (C t)) (hA t)
      (fun u=>(he u).1) (hn t) cv.continuousAt dA
    exact differentiable_seedUnit_entry A E t (fun i j=>(dA i j).differentiableAt)
      J.differentiableAt (det t) i

#print axioms actual_local_marginal_path
end AdS5CFT4.SUSY.FiniteSchur
