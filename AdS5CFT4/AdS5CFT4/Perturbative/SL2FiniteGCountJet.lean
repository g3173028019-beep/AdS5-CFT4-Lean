import AdS5CFT4.Perturbative.SL2PhysicalCouplingJet

/-! Both genuine partial derivatives of the *same* logarithmic physical
SL(2) Bethe count, jointly continuous on the chart. Its momentum
derivative is the positive reduced Gaudin found before. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def countGPartial(L:ℕ)(g p:ℝ):ℝ:=deriv (fun a=>countSL2 a L p) g
def countPPartial(L:ℕ)(g p:ℝ):ℝ:=deriv (countSL2 g L) p

theorem SL2_countG_jet (L:ℕ){g G p:ℝ}(Z:(g,p)∈couplingChart G):
    HasDerivAt (fun a=>countSL2 a L p) (deriv (fun a=>anglePairSL2 a p) g) g:=by
  have A:HasDerivAt (fun a=>anglePairSL2 a p) (deriv (fun a=>anglePairSL2 a p) g) g:=(SL2_g_jet Z).differentiableAt.hasDerivAt
  unfold countSL2
  exact A.const_add ((L:ℝ)*p)

theorem SL2_angleP_diff {g G p:ℝ}(Z:(g,p)∈couplingChart G):DifferentiableAt ℝ (anglePairSL2 g) p:=by
  have A:=coupling_chart_closed G Z
  have H:|g|≤G:=abs_le.mpr A.1
  have D:=bare_differentiable_at (g:=g) ((pairChart_closed_bound Z.2).trans (radius_le_one ((abs_nonneg g).trans H)))
  have B:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>pairExtra z.1 z.2) (g,p):=
    (pair_extra_smooth _ (extra_chart_sub G A)).contDiffAt (extra_open.mem_nhds (extra_chart_sub G A))
  have J:DifferentiableAt ℝ (fun x:ℝ=>(g,x)) p:=(differentiableAt_const g).prodMk differentiableAt_id
  have E:DifferentiableAt ℝ (pairExtra g) p:=
    (B.differentiableAt (by decide)).comp (g:=fun z:ℝ×ℝ=>pairExtra z.1 z.2) (f:=fun x:ℝ=>(g,x)) p J
  unfold anglePairSL2 scatteringAngle
  exact ((D.add ((actual_pair_derivative H Z.2).differentiableAt.const_mul 2)).sub
      ((actual_pair_derivative H Z.2).differentiableAt.const_mul 4)).add E

theorem SL2_countP_jet (L:ℕ){g G p:ℝ}(Z:(g,p)∈couplingChart G):
    HasDerivAt (countSL2 g L) ((L:ℝ)+deriv (anglePairSL2 g) p) p:=by
  unfold countSL2
  convert ((hasDerivAt_id p).const_mul (L:ℝ)).add ((SL2_angleP_diff Z).hasDerivAt) using 1
  · funext x;rfl
  · ring

theorem countG_cont(G:ℝ)(G0:0≤G)(L:ℕ):
    ContinuousOn (fun z:ℝ×ℝ=>countGPartial L z.1 z.2) (couplingChart G):=by
  exact (SL2_actual_g_partial_cont G G0).congr (fun z Z=>(SL2_countG_jet L Z).deriv)

theorem countP_cont(G:ℝ)(G0:0≤G)(L:ℕ):
    ContinuousOn (fun z:ℝ×ℝ=>countPPartial L z.1 z.2) (couplingChart G):=by
  exact (continuousOn_const.add ((physical_sl2_jet_cont G G0).mono (coupling_chart_closed G))).congr
    (fun z Z=>(SL2_countP_jet L Z).deriv)

theorem countP_positive {g G p:ℝ}(Z:(g,p)∈couplingChart G)(L:ℕ)(K:capSL2 G<(L:ℝ)):
    0<countPPartial L g p:=by
  have H:|g|≤G:=(abs_lt.mpr Z.1).le
  rw [countPPartial,(SL2_countP_jet L Z).deriv]
  exact SL2_positive_reduced H Z.2 L ((capSL2_uniform H).trans_lt K)

#print axioms countG_cont
#print axioms countP_cont
#print axioms countP_positive
end AdS5CFT4.Perturbative.BetheFiniteG
