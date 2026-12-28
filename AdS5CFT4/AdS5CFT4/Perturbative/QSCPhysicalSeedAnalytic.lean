import AdS5CFT4.Perturbative.QSCKonishiHighExistence

/-! Every literal finite normalized transfer factor is
holomorphic in actual upper rapidity on the high
domain. The actual approximate seed inverse is
differentiated only where its determinant is nonzero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

def MatrixDiffAt(A:ℂ→Mat4)(z:ℂ):Prop:=∀a b,DifferentiableAt ℂ (fun w=>A w a b) z

theorem matrixDiff_mul(A B:ℂ→Mat4)(z:ℂ)(H:MatrixDiffAt A z)(J:MatrixDiffAt B z):
    MatrixDiffAt (fun w=>A w*B w) z:=by
  intro a b
  change DifferentiableAt ℂ (∑i:Fin 4,fun w=>A w a i*B w i b) z
  exact DifferentiableAt.sum (fun i _=>(H a i).mul (J i b))

theorem matrixDiff_const(A:Mat4)(z:ℂ):MatrixDiffAt (fun _=>A) z:=fun _ _=>differentiableAt_const _
theorem matrixDiff_add(A B:ℂ→Mat4)(z:ℂ)(H:MatrixDiffAt A z)(J:MatrixDiffAt B z):
    MatrixDiffAt (fun w=>A w+B w) z:=fun a b=>(H a b).add (J a b)
theorem matrixDiff_sub(A B:ℂ→Mat4)(z:ℂ)(H:MatrixDiffAt A z)(J:MatrixDiffAt B z):
    MatrixDiffAt (fun w=>A w-B w) z:=fun a b=>(H a b).sub (J a b)

theorem matrixDiff_comp(A:ℂ→Mat4)(f:ℂ→ℂ)(z:ℂ)(H:MatrixDiffAt A (f z))
    (F:DifferentiableAt ℂ f z):MatrixDiffAt (fun w=>A (f w)) z:=fun a b=>(H a b).comp z F

theorem matrixDiff_inv(A:ℂ→Mat4)(z:ℂ)(H:MatrixDiffAt A z)(N:det (A z)≠0):
    MatrixDiffAt (fun w=>(A w)⁻¹) z:=fun a b=>differentiable_inverse_four A z H N a b

theorem upper_power_analytic(z:ℂ)(Z:0<z.im)(s:ℂ):AnalyticAt ℂ (fun w:ℂ=>w^s) z:=by
  have O:z∈Complex.slitPlane:=by rw [Complex.mem_slitPlane_iff];exact Or.inr Z.ne'
  have A:AnalyticAt ℂ (fun w:ℂ=>w) z:=analyticAt_id
  exact A.cpow analyticAt_const O

theorem powerDiag_diff(s:Vec4)(z:ℂ)(Z:0<z.im):MatrixDiffAt (fun w=>powerDiag w s) z:=by
  intro a b
  by_cases H:a=b
  · subst b
    simpa only [powerDiag,diagonal_apply_eq] using (upper_power_analytic z Z (s a)).differentiableAt
  · simp only [powerDiag,diagonal_apply_ne _ H]
    exact differentiableAt_const _

theorem physical_chart_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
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

theorem full_seed_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt S.full z:=by
  have Z0:0<z.im:=by linarith [Z.1]
  have H:AnalyticAt ℂ (fun w:ℂ=>w⁻¹) z:=analyticAt_id.inv (high_nonzero _ _ Z)
  have W:MatrixDiffAt S.matrix z⁻¹:=fun a i=>(B.analyticB _ (high_reciprocal _ B.radius_pos _ Z) a i).differentiableAt
  exact matrixDiff_mul _ _ z
    (matrixDiff_mul _ _ z (powerDiag_diff _ _ Z0) (matrixDiff_comp _ _ _ W H.differentiableAt))
    (powerDiag_diff _ _ Z0)

theorem high_half_shift(ρ:ℝ)(z:ℂ)(Z:High ρ z):High ρ (z+I/2):=by
  rw [show z+I/2=z+((1/2:ℝ):ℂ)*I by push_cast;ring]
  exact high_up _ _ Z _ (by norm_num)

theorem high_one_shift(ρ:ℝ)(z:ℂ)(Z:High ρ z):High ρ (z+I):=by
  simpa using high_up ρ z Z 1 zero_le_one

theorem source_zTransfer_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt (zTransfer (physicalPChart p) (physicalRChart r)) z:=by
  intro a b
  unfold zTransfer U
  simp only [Matrix.add_apply,vecMulVec_apply]
  have T:DifferentiableAt ℂ (fun w:ℂ=>w+I/2) z:=by fun_prop
  have P:=(physical_chart_diff S B _ (high_half_shift _ _ Z) a).1.comp z T
  have R:=(physical_chart_diff S B _ (high_half_shift _ _ Z) b).2.comp z T
  exact (differentiableAt_const _).add (P.mul R)

theorem seed_defect_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):MatrixDiffAt (normalizedDefect (physicalPChart p) (physicalRChart r) S.full) z:=by
  unfold normalizedDefect
  apply matrixDiff_sub
  · apply matrixDiff_mul
    · apply matrixDiff_mul
      · exact matrixDiff_inv _ _ (full_seed_diff S B z Z) (high_full_seed_det S B z Z)
      · exact source_zTransfer_diff S B z Z
    · exact matrixDiff_comp _ _ _ (full_seed_diff S B _ (high_one_shift _ _ Z)) (by fun_prop)
  · exact matrixDiff_const _ _

theorem orbit_defect_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z)(n:ℕ):MatrixDiffAt (fun w=>S.defects w n) z:=by
  let F:=normalizedDefect (physicalPChart p) (physicalRChart r) S.full
  have A:MatrixDiffAt F (rising z n):=seed_defect_diff S B _ (high_rising _ _ Z n)
  have H:DifferentiableAt ℂ (fun w:ℂ=>rising w n) z:=by unfold rising;fun_prop
  change MatrixDiffAt (fun w=>F (rising w n)) z
  exact matrixDiff_comp F (fun w=>rising w n) z A H

theorem finite_ordered_diff {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z)(n:ℕ):MatrixDiffAt (fun w=>ordered (S.defects w) n) z:=by
  induction n with
  | zero => exact matrixDiff_const _ _
  | succ n ih =>
    exact matrixDiff_mul _ _ _ ih (matrixDiff_add _ _ _ (matrixDiff_const _ _) (orbit_defect_diff S B z Z n))

#print axioms full_seed_diff
#print axioms seed_defect_diff
#print axioms finite_ordered_diff
end AdS5CFT4.Perturbative.QSC.MixedQ
