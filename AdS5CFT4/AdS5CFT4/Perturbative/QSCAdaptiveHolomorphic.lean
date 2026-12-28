import AdS5CFT4.Perturbative.QSCAdaptiveAnalytic
import AdS5CFT4.Perturbative.QSCOrderedUniformLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual holomorphy in rapidity of the adaptive
noninteger-dimension solution follows uniformly on
the genuine upper analytic chart. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology

theorem adaptive_ordered_uniform {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0):
    TendstoUniformlyOn (fun n z=>ordered (S.adaptiveDefects z) n) (fun z=>orderedLimit (S.adaptiveDefects z))
      atTop {z:ℂ|High B.radius z}:=
  ordered_uniform S.adaptiveDefects (fun n=>B.cap^2*towerMajor n) (towerMajor_sum.mul_left _) _
    (fun z Z n=>adaptive_orbit_uniform S B D Q N z Z n)

theorem adaptive_holomorphic {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):MatrixDiffAt S.adaptiveQ z:=by
  have A(a i:Fin 4):TendstoUniformlyOn (fun n w=>ordered (S.adaptiveDefects w) n a i)
      (fun w=>orderedLimit (S.adaptiveDefects w) a i) atTop {w:ℂ|High B.radius w}:=by
    have H:=adaptive_ordered_uniform S B D Q N
    rw [Metric.tendstoUniformlyOn_iff] at H ⊢
    intro ε E0
    filter_upwards [H ε E0] with n W w V
    have T:dist (orderedLimit (S.adaptiveDefects w) a i) (ordered (S.adaptiveDefects w) n a i)≤
        dist (orderedLimit (S.adaptiveDefects w)) (ordered (S.adaptiveDefects w) n):=by
      rw [dist_eq_norm,dist_eq_norm]
      exact norm_apply_le_linfty_opNorm _ _ _
    exact T.trans_lt (W w V)
  have K:MatrixDiffAt (fun w=>orderedLimit (S.adaptiveDefects w)) z:=by
    intro a i
    have U:∀ᶠ n in atTop,DifferentiableOn ℂ (fun w=>ordered (S.adaptiveDefects w) n a i) {w:ℂ|High B.radius w}:=
      Eventually.of_forall (fun n w W=>(generic_finite_ordered_diff S B w W n a i).differentiableWithinAt)
    have H: DifferentiableOn ℂ (fun w=>orderedLimit (S.adaptiveDefects w) a i) {w:ℂ|High B.radius w}:=
      (A a i).tendstoLocallyUniformlyOn.differentiableOn U (high_open _)
    exact (H z Z).differentiableAt ((high_open _).mem_nhds Z)
  unfold KinMatrixSeed.adaptiveQ builtQ
  exact matrixDiff_mul _ _ _ (generic_full_seed_diff S B z Z) K

#print axioms adaptive_holomorphic
end AdS5CFT4.Perturbative.QSC.MixedQ
