import AdS5CFT4.SUSY.FiniteSchurLocalGap
import AdS5CFT4.SUSY.FiniteSchurLocalCoupling
import AdS5CFT4.SUSY.FiniteSchurInitialSeed
/-! Genuine local isolated physical state tracking from one
pointwise gap, not a uniform-gap assumption along the path.
Choose the fixed measured eigenframe at the initial point;
the selected seed is a true eigenvector there. Continuity
of the actual Hermitian matrix supplies the required gap
and small mixing on an open neighborhood automatically. -/
noncomputable section
open BigOperators Matrix Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
variable {X:Type*}[TopologicalSpace X]

theorem actual_local_normalized_state(H:X→HMat I)(hH:∀t,(H t).IsHermitian)(t₀:X)(g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (Z:∀i,H t₀ (some i) none=0)
    (cont:∀i j,Continuous (fun t=>H t i j)):
    ∃U:Set X,∃h:t₀∈U,IsOpen U∧
      ∃E:U→ℝ,∃v:U→Option I→ℂ,Continuous E∧Continuous v∧
        E ⟨t₀,h⟩=seedEnergy (H t₀)∧v ⟨t₀,h⟩=pureSeed∧
        ∀t:U,E t∈window (seedEnergy (H t)) g∧normVecSq (v t)=1∧
          H t *ᵥ v t=(E t:ℂ) • v t∧49/53≤Complex.normSq (v t none)∧
          0<(v t none).re∧(v t none).im=0:=by
  let S:= {t:X|(∀i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|) ∧
    (∑i,couplingWeight (measuredCoupling (H t) (hH t)) i)≤g^2/16}
  have J:S∈𝓝 t₀:=(actual_local_gap H hH t₀ g hg G cont).and
    (actual_local_small_coupling H hH t₀ g hg Z cont)
  obtain ⟨U,hsub,hopen,hmem⟩:=mem_nhds_iff.mp J
  have UGap(t:U):∀i,g≤|seedEnergy (H t)-compE (H t) (hH t) i|:=(hsub t.2).1
  have UCoupling(t:U):(∑i,couplingWeight (measuredCoupling (H t) (hH t)) i)≤g^2/16:=(hsub t.2).2
  obtain ⟨E,v,cE,cv,path⟩:=actual_continuous_normalized_state
    (fun t:U=>H t) (fun t=>hH t) g hg UGap UCoupling
    (fun i j=>(cont i j).comp continuous_subtype_val)
  let z:U:=⟨t₀,hmem⟩
  have Gz:∀i,E z≠compE (H z) (hH z) i:=
    selected_resolvent_gap (H z) (hH z) (E z) g hg (UGap z) (path z).1
  have init:=actual_initial_seed (H z) (hH z) (E z) Gz Z (v z) (path z).2.1
    (path z).2.2.2.2.1 (path z).2.2.2.2.2 (path z).2.2.1
  exact ⟨U,hmem,hopen,E,v,cE,cv,init.1,init.2,path⟩

#print axioms actual_local_normalized_state
end AdS5CFT4.SUSY.FiniteSchur
