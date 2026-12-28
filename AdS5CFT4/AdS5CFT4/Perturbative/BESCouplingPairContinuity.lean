import AdS5CFT4.Perturbative.BESCouplingPairSeries
import AdS5CFT4.Perturbative.SL2FiniteGJetContinuity

/-! Joint continuity of the complete coupling derivative. Together with
the separately measured momentum derivative this controls the same
physical quantum-number root, without truncating its dressing tower. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MagnonRep BetheFiniteG
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem term_pair_smooth(k:ℕ×ℕ):
    ContDiff ℝ 1 (fun z:ℝ×ℝ=>allTerm z.1 z.2 (-z.2) k):=by
  by_cases H:k.1<k.2
  · simp only [allTerm,H,if_true]
    exact ((coefficient_smooth k.1 k.2).comp contDiff_fst).mul (wedge_pair_smooth k.1 k.2)
  · simp [allTerm,H,contDiff_const]

theorem termG_cont(k:ℕ×ℕ):Continuous (fun z:ℝ×ℝ=>termG z.1 z.2 (-z.2) k):=by
  have E(z:ℝ×ℝ):termG z.1 z.2 (-z.2) k=
      fderiv ℝ (fun z:ℝ×ℝ=>allTerm z.1 z.2 (-z.2) k) z (1,0):=by
    have A:HasDerivAt (fun g:ℝ=>(g,z.2)) (1,0) z.1:=(hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have F:=(((term_pair_smooth k).differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt_of_eq z.1 A rfl)
    exact (termG_jet z.1 z.2 (-z.2) k).unique F
  simp_rw [E]
  exact ((term_pair_smooth k).continuous_fderiv (by decide)).clm_apply continuous_const

def couplingChart(G:ℝ):Set (ℝ×ℝ):=Ioo (-G) G ×ˢ pairChart G
theorem couplingChart_open(G:ℝ):IsOpen (couplingChart G):=isOpen_Ioo.prod (pairChart_open G)

theorem actual_pairG_jet_cont(G:ℝ):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (fun g=>theta g z.2 (-z.2)) z.1) (couplingChart G):=by
  have E(z:ℝ×ℝ)(Z:z∈couplingChart G):
    deriv (fun g=>theta g z.2 (-z.2)) z.1=∑'k:ℕ×ℕ,termG z.1 z.2 (-z.2) k:=
      (actual_phaseG_derivative (abs_lt.mpr Z.1) (pairChart_closed_bound Z.2)).deriv
  apply ContinuousOn.congr ?_ E
  apply continuousOn_tsum (fun k=>(termG_cont k).continuousOn) (gPairMajor_summable G)
  intro k z Z
  exact actual_termG_bound (abs_lt.mpr Z.1).le (pairChart_closed_bound Z.2) k

#print axioms actual_pairG_jet_cont
end AdS5CFT4.Perturbative.BES
