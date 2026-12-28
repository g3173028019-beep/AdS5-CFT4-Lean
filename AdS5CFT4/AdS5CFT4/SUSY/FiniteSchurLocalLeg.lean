import AdS5CFT4.SUSY.FiniteSchurMarginalLeg
/-! The local marginal existence theorem supplies precisely the
physical at-point certificates used by the uniform finite OPE
variation bound. Start from a single measured simple seed
point, obtain a nonempty real interval, and evaluate the
genuine normalized state and energy there. -/
noncomputable section
open BigOperators Matrix Filter Set Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_local_marginal_leg(H C:ℝ→HMat I)(hH:∀t,(H t).IsHermitian)(t₀ g:ℝ)(hg:0<g)
    (G:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hH t₀) i|)
    (Z:∀i,H t₀ (some i) none=0)
    (dH:∀t i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t):
    ∃δ:ℝ,0<δ∧∃A:MarginalLeg I,A.H=H∧A.C=C∧A.g=g∧
      Continuous A.E∧Continuous A.v∧A.E t₀=seedEnergy (H t₀)∧A.v t₀=pureSeed∧
      ∀t∈Ioo (t₀-δ) (t₀+δ),Nonempty (LegAt A t):=by
  have cH(i j:Option I):Continuous (fun t=>H t i j):=
    continuous_iff_continuousAt.mpr fun t=>(dH t i j).continuousAt
  obtain ⟨δ,hδ,E,v,cE,cv,E0,V0,path⟩:=actual_local_marginal_path H C hH t₀ g hg G Z dH
  obtain ⟨ε,hε,U⟩:=actual_local_interval H hH t₀ g hg G Z cH
  let A:MarginalLeg I:=⟨H,C,E,v,g⟩
  refine ⟨min δ ε,lt_min hδ hε,A,rfl,rfl,rfl,cE,cv,E0,V0,?_⟩
  intro t ht
  have ht1:t∈Ioo (t₀-δ) (t₀+δ):=
    ⟨by linarith [ht.1,min_le_left δ ε],by linarith [ht.2,min_le_left δ ε]⟩
  have ht2:t∈Icc (t₀-ε) (t₀+ε):=
    ⟨by linarith [ht.1,min_le_right δ ε],by linarith [ht.2,min_le_right δ ε]⟩
  have P:=path t ht1
  have Eeq:∀ᶠ s in 𝓝 t,H s *ᵥ v s=(E s:ℂ) • v s:=by
    filter_upwards [isOpen_Ioo.mem_nhds ht1] with s hs
    exact (path s hs).2.2.1
  have Norm:∀ᶠ s in 𝓝 t,normVecSq (v s)=1:=by
    filter_upwards [isOpen_Ioo.mem_nhds ht1] with s hs
    exact (path s hs).2.1
  exact ⟨⟨hg,hH t,Eeq,Norm,dH t,P.2.2.2.2.2.2.1,P.2.2.2.2.2.2.2,
    (U t ht2).1,(U t ht2).2,P.1⟩⟩

#print axioms actual_local_marginal_leg
end AdS5CFT4.SUSY.FiniteSchur
