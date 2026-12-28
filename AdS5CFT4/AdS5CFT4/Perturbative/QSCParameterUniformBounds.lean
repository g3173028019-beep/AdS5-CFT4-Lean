import AdS5CFT4.Perturbative.QSCParameterMatrixFamily
import Mathlib.Analysis.Normed.Group.Bounded

/-! Compactness of the same physical parameter space
upgrades pointwise seed estimates to a single actual
radius and cap, simultaneously for every trial. The
inverse bound uses nondegeneracy of the literal charge
basis; no global absence of zeros is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric Filter
open scoped Matrix.Norms.Operator Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem family_uniform_invertible(B:E × ℂ → Mat4)(A:Continuous B)
    (N:∀x,det (B (x,0))≠0)(R:ℝ)(R0:0<R):
    ∃ρ:ℝ,0<ρ ∧ ρ<R ∧ ∀x:E,∀w:ℂ,‖w‖≤ρ → det (B (x,w))≠0:=by
  have O:IsOpen {q:E × ℂ|det (B q)≠0}:=isOpen_ne_fun A.matrix_det continuous_const
  have P:(Set.univ:Set E) ×ˢ ({0}:Set ℂ)⊆{q:E × ℂ|det (B q)≠0}:=by
    intro q Q
    have W:q.2=0:=Q.2
    rw [show q=(q.1,0) by ext <;>simp [W]]
    exact N q.1
  obtain ⟨U,V,UO,VO,X,Y,H⟩:=generalized_tube_lemma isCompact_univ isCompact_singleton O P
  have Z:(0:ℂ)∈V:=Y (by simp)
  obtain ⟨δ,D,T⟩:=Metric.isOpen_iff.mp VO 0 Z
  let ρ:=min (δ/2) (R/2)
  have ρ0:0<ρ:=lt_min (by linarith) (by linarith)
  have ρR:ρ<R:=(min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ,ρ0,ρR,?_⟩
  intro x w W
  have J:w∈ball (0:ℂ) δ:=by
    rw [mem_ball,dist_eq_norm,sub_zero]
    exact W.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact H ⟨X (Set.mem_univ x),T J⟩

theorem matrix_inverse_on(E':Type*) [TopologicalSpace E'](K:Set E')(B:E' → Mat4)
    (H:ContinuousOn B K)(N:∀x∈K,det (B x)≠0):ContinuousOn (fun x => (B x)⁻¹) K:=by
  intro x X
  have J:ContinuousAt (fun M:Mat4 => M⁻¹) (B x):=by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (N x X)
  exact J.comp_continuousWithinAt (H x X)

structure FamilySeedBounds {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k) where
  radius:ℝ
  radiusPos:0<radius
  radiusWithin:radius<X.radius
  cap:ℝ
  capOne:1≤cap
  allBounds:∀x:E,SeedBounds (S.at x)
  radiusEq:∀x,(allBounds x).radius=radius
  capEq:∀x,(allBounds x).cap=cap

theorem family_seed_uniform_bounds {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k):
    Nonempty (FamilySeedBounds S):=by
  let B:E × ℂ → Mat4:=fun q => (S.at q.1).matrix q.2
  have A:Continuous B:=S.matrixCont
  have N:∀x:E,det (B (x,0))≠0:=by
    intro x
    change det ((S.at x).matrix 0)≠0
    rw [(S.at x).leading]
    exact kin_leading_det _ _ _ (X.dimLow x) (X.dimHigh x) (X.products x)
  obtain ⟨ρ,ρ0,ρR,H⟩:=family_uniform_invertible B A N X.radius X.radiusPos
  let K:=paramDisk E ρ
  have KC:IsCompact K:=isCompact_univ.prod (isCompact_closedBall 0 ρ)
  have J:∀q∈K,det (B q)≠0:=by
    intro q Q
    apply H q.1 q.2
    simpa [mem_closedBall,dist_eq_norm] using Q.2
  have C:=matrix_inverse_on _ K B A.continuousOn J
  obtain ⟨b,HB⟩:=KC.exists_bound_of_continuousOn A.continuousOn
  obtain ⟨i,HI⟩:=KC.exists_bound_of_continuousOn C
  obtain ⟨r,HR⟩:=KC.exists_bound_of_continuousOn (S.correctedCont ρ ρR)
  let M:=max 1 (max b (max i r))
  have B1:b≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have I1:i≤M:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have R1:r≤M:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have mem(x:E)(w:ℂ)(W:‖w‖<ρ):(x,w)∈K:=⟨Set.mem_univ _,by simpa [mem_closedBall,dist_eq_norm] using W.le⟩
  have ana(x:E)(w:ℂ)(W:‖w‖<ρ):closedBall (0:ℂ) X.radius∈𝓝 w:=
    mem_of_superset (isOpen_ball.mem_nhds (by simpa [mem_ball,dist_eq_norm] using W.trans ρR : w∈ball (0:ℂ) X.radius)) ball_subset_closedBall
  let U(x:E):SeedBounds (S.at x):=
    {radius:=ρ
     radius_pos:=ρ0
     cap:=M
     cap_one:=le_max_left _ _
     invBound:=fun w W => ⟨H x w W.le,(HI _ (mem x w W)).trans I1⟩
     seedBound:=fun w W => (HB _ (mem x w W)).trans B1
     remBound:=fun w W => (HR _ (mem x w W)).trans R1
     analyticB:=fun w _ a j => ((S.cols j).entire x a).analyticAt w
     analyticP:=fun w W a => (X.pDiff x a).analyticAt (ana x w W)
     analyticR:=fun w W a => (X.rDiff x a).analyticAt (ana x w W)}
  exact ⟨⟨ρ,ρ0,ρR,M,le_max_left _ _,U,fun _ => rfl,fun _ => rfl⟩⟩

#print axioms family_uniform_invertible
#print axioms family_seed_uniform_bounds
end AdS5CFT4.Perturbative.QSC.MixedQ
