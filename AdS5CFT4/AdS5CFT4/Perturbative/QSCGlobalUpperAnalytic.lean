import AdS5CFT4.Perturbative.QSCGlobalUpperTransport

/-! Gluing the actual high-rapidity solution downward
does not require artificial height-dependent branches.
Any fixed sufficiently high iterate works on a whole
neighborhood, so the extended physical mixed matrix
is holomorphic on the full upper half-plane. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def UpperDiff(P:ℂ→Vec4):Prop:=∀z:ℂ,0<z.im→∀a,DifferentiableAt ℂ (fun w=>P w a) z

theorem zTransfer_upper_diff(P R:ℂ→Vec4)(A:UpperDiff P)(B:UpperDiff R)(z:ℂ)(Z:0<z.im):
    MatrixDiffAt (zTransfer P R) z:=by
  intro a b
  unfold zTransfer U
  simp only [Matrix.add_apply,vecMulVec_apply]
  have T:DifferentiableAt ℂ (fun w:ℂ=>w+I/2) z:=by fun_prop
  have J:0<(z+I/2).im:=by simp [Complex.add_im,Complex.div_im];linarith
  exact (differentiableAt_const _).add (((A _ J a).comp z T).mul ((B _ J b).comp z T))

theorem zChain_upper_diff(P R:ℂ→Vec4)(A:UpperDiff P)(B:UpperDiff R)(z:ℂ)(Z:0<z.im)(n:ℕ):
    MatrixDiffAt (fun w=>zChain P R w n) z:=by
  induction n with
  | zero => exact matrixDiff_const _ _
  | succ n ih =>
    have J:0<(rising z n).im:=by
      rw [rising_im]
      have T:0≤(n:ℝ):=by positivity
      linarith
    have W:DifferentiableAt ℂ (fun w:ℂ=>rising w n) z:=by unfold rising;fun_prop
    exact matrixDiff_mul _ _ _ ih (matrixDiff_comp (zTransfer P R) (fun w=>rising w n) z
      (zTransfer_upper_diff P R A B _ J) W)

theorem extend_upper_holomorphic(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (A:UpperDiff P)(B:UpperDiff R)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))
    (G:∀z,Above H z→MatrixDiffAt Q z)(z:ℂ)(Z:0<z.im):
    MatrixDiffAt (extendUpper P R Q H) z:=by
  let n:=heightIndex H z
  have J:Above H (rising z n):=heightIndex_spec H z
  have W:DifferentiableAt ℂ (fun w:ℂ=>rising w n) z:=by unfold rising;fun_prop
  have D:MatrixDiffAt (fun w=>zChain P R w n*Q (rising w n)) z:=
    matrixDiff_mul _ _ _ (zChain_upper_diff P R A B z Z n)
      (matrixDiff_comp _ _ _ (G _ J) W)
  have L:∀ᶠ w in 𝓝 z,Above H (rising w n):=W.continuousAt.preimage_mem_nhds ((above_open _).mem_nhds J)
  intro a b
  apply (D a b).congr_of_eventuallyEq
  filter_upwards [L] with w W'
  exact congrArg (fun M:Mat4=>M a b) (extend_at_any_height P R Q H F w n W')

#print axioms extend_upper_holomorphic
end AdS5CFT4.Perturbative.QSC.MixedQ
