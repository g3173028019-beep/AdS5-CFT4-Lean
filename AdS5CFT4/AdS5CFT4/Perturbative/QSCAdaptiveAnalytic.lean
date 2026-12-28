import AdS5CFT4.Perturbative.QSCAdaptiveOrdered
import AdS5CFT4.Perturbative.QSCPhysicalSeedAnalytic

/-! Reuse the already verified true physical matrix
calculus with arbitrary finite asymptotic seed order.
Adaptivity changes only the exponent budget, not the
underlying upper-chart P, R or finite products. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator
theorem generic_physical_chart_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z)(a:Fin 4):
    DifferentiableAt ℂ (fun w=>physicalPChart p w a) z ∧
      DifferentiableAt ℂ (fun w=>physicalRChart r w a) z:=by
  have Z0:0<z.im:=by linarith [Z.1]
  have Z1:=high_nonzero _ _ Z
  have H:AnalyticAt ℂ (fun w:ℂ=>w⁻¹) z:=analyticAt_id.inv Z1
  have P:AnalyticAt ℂ (fun w=>p w a) z⁻¹:=B.analyticP _ (high_reciprocal _ B.radius_pos _ Z) a
  have R:AnalyticAt ℂ (fun w=>r w a) z⁻¹:=B.analyticR _ (high_reciprocal _ B.radius_pos _ Z) a
  exact ⟨(((upper_power_analytic z Z0 _).mul (P.comp H)).differentiableAt),
    (((upper_power_analytic z Z0 _).mul (R.comp H)).differentiableAt)⟩

theorem generic_full_seed_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt S.full z:=by
  have Z0:0<z.im:=by linarith [Z.1]
  have H:AnalyticAt ℂ (fun w:ℂ=>w⁻¹) z:=analyticAt_id.inv (high_nonzero _ _ Z)
  have W:MatrixDiffAt S.matrix z⁻¹:=fun a i=>(B.analyticB _ (high_reciprocal _ B.radius_pos _ Z) a i).differentiableAt
  exact matrixDiff_mul _ _ z
    (matrixDiff_mul _ _ z (powerDiag_diff _ _ Z0) (matrixDiff_comp _ _ _ W H.differentiableAt))
    (powerDiag_diff _ _ Z0)

theorem generic_source_zTransfer_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt (zTransfer (physicalPChart p) (physicalRChart r)) z:=by
  intro a b
  unfold zTransfer U
  simp only [Matrix.add_apply,vecMulVec_apply]
  have T:DifferentiableAt ℂ (fun w:ℂ=>w+I/2) z:=by fun_prop
  have P:=(generic_physical_chart_diff S B _ (high_half_shift _ _ Z) a).1.comp z T
  have R:=(generic_physical_chart_diff S B _ (high_half_shift _ _ Z) b).2.comp z T
  exact (differentiableAt_const _).add (P.mul R)

theorem generic_seed_defect_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt (normalizedDefect (physicalPChart p) (physicalRChart r) S.full) z:=by
  unfold normalizedDefect
  apply matrixDiff_sub
  · apply matrixDiff_mul
    · apply matrixDiff_mul
      · exact matrixDiff_inv _ _ (generic_full_seed_diff S B z Z) (high_full_seed_det S B z Z)
      · exact generic_source_zTransfer_diff S B z Z
    · exact matrixDiff_comp _ _ _ (generic_full_seed_diff S B _ (high_one_shift _ _ Z)) (by fun_prop)
  · exact matrixDiff_const _ _

theorem generic_orbit_defect_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z)(n:ℕ):MatrixDiffAt (fun w=>S.adaptiveDefects w n) z:=by
  let F:=normalizedDefect (physicalPChart p) (physicalRChart r) S.full
  have A:MatrixDiffAt F (rising z n):=generic_seed_defect_diff S B _ (high_rising _ _ Z n)
  have H:DifferentiableAt ℂ (fun w:ℂ=>rising w n) z:=by unfold rising;fun_prop
  change MatrixDiffAt (fun w=>F (rising w n)) z
  exact matrixDiff_comp F (fun w=>rising w n) z A H

theorem generic_finite_ordered_diff {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z)(n:ℕ):MatrixDiffAt (fun w=>ordered (S.adaptiveDefects w) n) z:=by
  induction n with
  | zero => exact matrixDiff_const _ _
  | succ n ih =>
    exact matrixDiff_mul _ _ _ ih (matrixDiff_add _ _ _ (matrixDiff_const _ _) (generic_orbit_defect_diff S B z Z n))

#print axioms generic_finite_ordered_diff
end AdS5CFT4.Perturbative.QSC.MixedQ
