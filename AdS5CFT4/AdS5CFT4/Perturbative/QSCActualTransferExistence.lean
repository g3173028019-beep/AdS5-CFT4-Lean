import AdS5CFT4.Perturbative.QSCMixedDetVerticalOrbit
import AdS5CFT4.Perturbative.QSCOrderedTransferLimit
import Mathlib.Analysis.Matrix.Normed

/-! Actual mixed-Q downward iteration, source 1504.06640v3
Eqs.(19)–(22). An approximate asymptotic matrix B is not
postulated to be a physical Q solution. On every regular
vertical orbit where B is invertible and its conjugated
transfer defect is norm-summable, the actual finite
physical backward iterate has a genuine infinite limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

def zTransfer(p r:ℂ→Vec4)(z:ℂ):Mat4:=U (p (z+I/2)) (r (z+I/2))
def normalizedDefect(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ):Mat4:=
  (B z)⁻¹*zTransfer p r z*B (z+I)-1
def defectOrbit(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)(n:ℕ):Mat4:=
  normalizedDefect p r B (rising z n)
def builtQ(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ):Mat4:=
  B z*orderedLimit (defectOrbit p r B z)

theorem rising_succ(z:ℂ)(n:ℕ):rising z (n+1)=rising z n+I:=by unfold rising;push_cast;ring
theorem rising_translate(z:ℂ)(n:ℕ):rising (z+I) n=rising z (n+1):=by unfold rising;push_cast;ring
theorem rising_zero(z:ℂ):rising z 0=z:=by simp [rising]

theorem defect_step(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)(N:det (B z)≠0):
    B z*(1+normalizedDefect p r B z)=zTransfer p r z*B (z+I):=by
  unfold normalizedDefect
  rw [add_sub_cancel,←mul_assoc,←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr N),one_mul]

theorem actual_builtQ_transport(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)
    (D:det (B z)≠0)(S:Summable (fun n=>‖defectOrbit p r B z n‖)):
    builtQ p r B z=zTransfer p r z*builtQ p r B (z+I):=by
  unfold builtQ
  rw [ordered_limit_shift _ S,←mul_assoc]
  have E:defectOrbit p r B z 0=normalizedDefect p r B z:=by rw [defectOrbit,rising_zero]
  rw [E,defect_step _ _ _ _ D,mul_assoc]
  have E2:(fun n:ℕ=>defectOrbit p r B z (n+1))=defectOrbit p r B (z+I):=by
    funext n
    exact congrArg (normalizedDefect p r B) (rising_translate z n).symm
  rw [E2]

def zChain(p r:ℂ→Vec4)(z:ℂ):ℕ→Mat4
  | 0 => 1
  | n+1 => zChain p r z n*zTransfer p r (rising z n)

theorem actual_finite_seed(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)
    (D:∀n,det (B (rising z n))≠0)(n:ℕ):
    B z*ordered (defectOrbit p r B z) n=zChain p r z n*B (rising z n):=by
  induction n with
  | zero =>simp [ordered,zChain,rising_zero]
  | succ n ih =>
    rw [ordered,←mul_assoc,ih,mul_assoc,zChain,Matrix.mul_assoc]
    simp only [defectOrbit,rising_succ]
    rw [defect_step _ _ _ _ (D n)]

theorem actual_finite_transport_limit(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)
    (D:∀n,det (B (rising z n))≠0)(S:Summable (fun n=>‖defectOrbit p r B z n‖)):
    Tendsto (fun n=>zChain p r z n*B (rising z n)) atTop (𝓝 (builtQ p r B z)):=by
  exact ((ordered_tendsto _ S).const_mul (B z)).congr (actual_finite_seed p r B z D)

theorem actual_zChain_det(p r:ℂ→Vec4)(z:ℂ)
    (D:∀n,r (rising z n+I/2)⬝ᵥp (rising z n+I/2)=0)(n:ℕ):
    det (zChain p r z n)=1:=by
  induction n with
  | zero =>simp [zChain]
  | succ n ih =>rw [zChain,det_mul,ih,zTransfer,U_det_one _ _ (D n),one_mul]

theorem actual_builtQ_det(p r:ℂ→Vec4)(B:ℂ→Mat4)(z:ℂ)
    (D:∀n,det (B (rising z n))≠0)(S:Summable (fun n=>‖defectOrbit p r B z n‖))
    (R:∀n,r (rising z n+I/2)⬝ᵥp (rising z n+I/2)=0)
    (c:ℂ)(L:Tendsto (fun n=>det (B (rising z n))) atTop (𝓝 c)):
    det (builtQ p r B z)=c:=by
  have A:Continuous (fun M:Mat4=>det M):=continuous_id.matrix_det
  have H:=A.continuousAt.tendsto.comp (actual_finite_transport_limit p r B z D S)
  have J:Tendsto (fun n:ℕ=>det (B (rising z n))) atTop (𝓝 (det (builtQ p r B z))):=by
    apply H.congr
    intro n
    change det (zChain p r z n*B (rising z n))=_
    rw [det_mul,actual_zChain_det p r z R,one_mul]
  exact tendsto_nhds_unique J L

#print axioms actual_builtQ_transport
#print axioms actual_finite_transport_limit
#print axioms actual_builtQ_det
end AdS5CFT4.Perturbative.QSC.MixedQ
