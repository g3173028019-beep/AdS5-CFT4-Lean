import AdS5CFT4.Perturbative.QSCPhysicalSeedAnalytic
import AdS5CFT4.Perturbative.QSCOrderedUniformLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The actual constructed high-rapidity mixed Q
solution is holomorphic on the open upper chart.
Uniform convergence is proved with the already
established absolute physical defect majorant, rather
than inferring analyticity from orbitwise existence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem high_ordered_uniform {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0):
    TendstoUniformlyOn (fun n z=>ordered (S.defects z) n) (fun z=>orderedLimit (S.defects z))
      atTop {z:ℂ|High B.radius z}:=
  ordered_uniform S.defects (fun n=>B.cap^2*towerMajor n) (towerMajor_sum.mul_left _) _
    (fun z Z n=>actual_orbit_defect_uniform S B D E N z Z n)

theorem high_ordered_entry_uniform {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(a i:Fin 4):
    TendstoUniformlyOn (fun n z=>ordered (S.defects z) n a i) (fun z=>orderedLimit (S.defects z) a i)
      atTop {z:ℂ|High B.radius z}:=by
  have H:=high_ordered_uniform S B D E N
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε E0
  filter_upwards [H ε E0] with n W z Z
  have T:dist (orderedLimit (S.defects z) a i) (ordered (S.defects z) n a i)≤
      dist (orderedLimit (S.defects z)) (ordered (S.defects z) n):=by
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_apply_le_linfty_opNorm _ _ _
  exact T.trans_lt (W z Z)

theorem high_ordered_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    MatrixDiffAt (fun w=>orderedLimit (S.defects w)) z:=by
  intro a i
  have A:∀ᶠ n in atTop, DifferentiableOn ℂ (fun w=>ordered (S.defects w) n a i) {z:ℂ|High B.radius z}:=
    Eventually.of_forall (fun n w W=>(finite_ordered_diff S B w W n a i).differentiableWithinAt)
  have K: DifferentiableOn ℂ (fun w=>orderedLimit (S.defects w) a i) {z:ℂ|High B.radius z}:=
    (high_ordered_entry_uniform S B D E N a i).tendstoLocallyUniformlyOn.differentiableOn A (high_open _)
  exact (K z Z).differentiableAt ((high_open _).mem_nhds Z)

theorem high_actual_holomorphic {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):MatrixDiffAt S.highQ z:=by
  unfold KinMatrixSeed.highQ builtQ
  exact matrixDiff_mul _ _ _ (full_seed_diff S B z Z) (high_ordered_diff S B D E N z Z)

#print axioms high_ordered_uniform
#print axioms high_actual_holomorphic
end AdS5CFT4.Perturbative.QSC.MixedQ
