import AdS5CFT4.SUSY.FullMixedStableRootBound
import Mathlib.Topology.UniformSpace.HeineCantor
/-! Complete the reverse spectral-closeness statement using
the true uniform finite-matrix eigenvalue bound and joint
continuity of the actual characteristic determinant on a
compact disk. This is convergence of finite spectral SETS;
no tracking of individual degenerate eigenvectors. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Filter Polynomial Metric
open scoped Classical Topology
theorem joint_family_eval {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):
    Continuous (fun p:ℂ × ℂ=>(stableFamily (m:=m) h p.1).charpoly.eval p.2):=by
  classical
  let b:=Module.Free.chooseBasis ℂ (StableQuot K L m)
  simp_rw [←LinearMap.charpoly_toMatrix _ b,Matrix.eval_charpoly,stableFamily,map_add,map_smul]
  apply Continuous.matrix_det
  have C:Continuous (fun p:ℂ × ℂ=>Matrix.scalar (Module.Free.ChooseBasisIndex ℂ (StableQuot K L m)) p.2):=by
    apply continuous_matrix
    intro i j
    by_cases H:i=j
    · subst j
      simpa [Matrix.scalar,Matrix.diagonal] using (continuous_snd:Continuous (fun p:ℂ × ℂ=>p.2))
    · simpa [Matrix.scalar,Matrix.diagonal,H] using (continuous_const:Continuous (fun _:ℂ × ℂ=>(0:ℂ)))
  exact C.sub (continuous_const.add (continuous_fst.smul continuous_const))

theorem finite_root_near_planar {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(HH:spinHerm h)
    (δ:ℝ)(D:0<δ):
    ∀ᶠ n:ℕ in atTop,∀e:ℂ,(stableFamily (m:=m) h (rankSequence m n)).charpoly.IsRoot e→
      ∃z:ℂ,(stablePlanarH (m:=m) h).charpoly.IsRoot z∧z.im=0∧‖e-z‖<δ:=by
  obtain ⟨R,R0,B⟩:=stable_uniform_root_bound (m:=m) h
  let Kset: Set (ℂ × ℂ):=closedBall 0 1 ×ˢ closedBall 0 R
  let f:=fun p:ℂ × ℂ=>(stableFamily (m:=m) h p.1).charpoly.eval p.2
  have C:IsCompact Kset:=(isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) R)
  have U:UniformContinuousOn f Kset:=C.uniformContinuousOn_of_continuous (joint_family_eval h (m:=m)).continuousOn
  let d:=Module.finrank ℂ (StableQuot K L m)
  obtain ⟨η,Hη,W⟩:=(Metric.uniformContinuousOn_iff.mp U) (δ^d) (pow_pos D _)
  have T:Tendsto (fun n=>‖rankSequence m n‖) atTop (𝓝 0):=by simpa using (rankSequence_limit m).norm
  have E:=T.eventually (gt_mem_nhds (lt_min (by norm_num : (0:ℝ)<1) Hη))
  filter_upwards [E] with n Hn
  intro e Er
  have Lt:‖rankSequence m n‖≤1:=((lt_min_iff.mp Hn).1).le
  have Et:‖rankSequence m n‖<η:=(lt_min_iff.mp Hn).2
  have Rb:‖e‖≤R:=B _ _ Lt Er
  have X:(rankSequence m n,e)∈Kset:=by exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using Lt,
      by simpa [Metric.mem_closedBall,dist_zero_right] using Rb⟩
  have Y:((0:ℂ),e)∈Kset:=by exact ⟨by simp,by simpa [Metric.mem_closedBall,dist_zero_right] using Rb⟩
  have L:=W (0,e) Y (rankSequence m n,e) X (by
    rw [dist_prod_same_right,dist_comm,dist_zero_right];exact Et)
  have Z:(stableFamily (m:=m) h (rankSequence m n)).charpoly.eval e=0:=Er
  have L0:‖(stablePlanarH (m:=m) h).charpoly.eval e‖<δ^d:=by
    change dist ((stableFamily (m:=m) h 0).charpoly.eval e)
      ((stableFamily (m:=m) h (rankSequence m n)).charpoly.eval e)<δ^d at L
    rw [Z,dist_zero_right] at L
    simpa [stableFamily] using L
  by_contra H
  have H0:∀z∈(stablePlanarH (m:=m) h).charpoly.roots,δ≤‖e-z‖:=by
    intro z Hz
    have F: (stablePlanarH (m:=m) h).charpoly.IsRoot z:=
      (mem_roots (LinearMap.charpoly_monic _).ne_zero).mp Hz
    exact not_lt.mp (fun E=>H ⟨z,F,planar_root_real h HH z F,E⟩)
  have Q:=monic_root_lower _ (LinearMap.charpoly_monic (stablePlanarH (m:=m) h)) e δ D.le H0
  rw [LinearMap.charpoly_natDegree] at Q
  exact (not_lt_of_ge Q) L0

#print axioms joint_family_eval
#print axioms finite_root_near_planar
end AdS5CFT4.SUSY.FullMixed
