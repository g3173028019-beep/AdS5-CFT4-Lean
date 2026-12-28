import AdS5CFT4.SUSY.RieszClusterCurvaturePhysical
import AdS5CFT4.SUSY.RieszLocalRank
/-! Actual local cluster frame without resolving degeneracies into smooth
individual eigenvectors. The direct projector intertwiner has determinant
one at the base point and is invertible in a genuine neighborhood. It
transports the entire fixed reference subspace with its measured metric;
no smooth diagonalization is taken as an input. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def directFrame(P P₀:Mat J):Mat J:=P*P₀+(1-P)*(1-P₀)

lemma direct_base(P:Mat J)(I:P*P=P):directFrame P P=1:=by
  unfold directFrame
  calc
    _=1-P-P+P*P+P*P:=by noncomm_ring
    _=1:=by rw [I];abel

lemma actual_direct_intertwines(P P₀:Mat J)(I:P*P=P)(I₀:P₀*P₀=P₀):
    directFrame P P₀*P₀=P*directFrame P P₀:=by
  unfold directFrame
  calc
    _=P*(P₀*P₀)+(1-P)*(P₀-P₀*P₀):=by noncomm_ring
    _=P*P₀:=by rw [I₀,sub_self,mul_zero,add_zero]
    _=(P*P)*P₀+(P-P*P)*(1-P₀):=by rw [I,sub_self,zero_mul,add_zero]
    _=_:=by noncomm_ring

lemma actual_direct_similarity(P P₀:Mat J)(I:P*P=P)(I₀:P₀*P₀=P₀)
    (D:IsUnit (directFrame P P₀).det):directFrame P P₀*P₀*(directFrame P P₀)⁻¹=P:=by
  rw [actual_direct_intertwines P P₀ I I₀,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ D,mul_one]

lemma actual_direct_metric(P P₀:Mat J)(I:P*P=P)(I₀:P₀*P₀=P₀)(S:star P=P)(S₀:star P₀=P₀):
    star (directFrame P P₀)*directFrame P P₀*P₀=P₀*(star (directFrame P P₀)*directFrame P P₀):=by
  have E:=actual_direct_intertwines P P₀ I I₀
  have T:=congrArg star E
  simp only [star_mul,S,S₀] at T
  calc
    _=star (directFrame P P₀)*(directFrame P P₀*P₀):=by rw [Matrix.mul_assoc]
    _=(star (directFrame P P₀)*P)*directFrame P P₀:=by rw [E,Matrix.mul_assoc]
    _=_:=by rw [←T,Matrix.mul_assoc]

theorem actual_local_cluster_frame{X:Type*}[TopologicalSpace X](H:X→Mat J)
    (hH:∀t,(H t).IsHermitian)(t₀:X)(D:ContinuousAt H t₀)
    (c:ℂ)(r:ℝ)(hr:0<r)(G₀:contourFree (H t₀) c r):
    let P:=fun t=>projector (H t) c r
    let W:=fun t=>directFrame (P t) (P t₀)
    W t₀=1 ∧ ContinuousAt W t₀ ∧
    ∀ᶠ t in 𝓝 t₀,contourFree (H t) c r ∧
      IsUnit (W t).det ∧ W t*(W t)⁻¹=1 ∧ (W t)⁻¹*W t=1 ∧
      W t*P t₀*(W t)⁻¹=P t ∧
      star (W t)*W t*P t₀=P t₀*(star (W t)*W t) ∧ (P t).rank=(P t₀).rank:=by
  dsimp only
  let P:=fun t=>projector (H t) c r
  let W:=fun t=>directFrame (P t) (P t₀)
  have F₀:∀i,((hH t₀).eigenvalues i:ℂ)∉sphere c r:=(physical_contour_free_iff (hH t₀) c r).mp G₀
  have I₀:=actual_idempotent (hH t₀) c r hr F₀
  have S₀:=actual_selfadjoint (hH t₀) c r hr F₀
  have W₀:W t₀=1:=direct_base (P t₀) I₀
  have CP:ContinuousAt P t₀:=(actual_projector_continuousAt (H t₀) c r hr.le G₀).comp D
  have CW:ContinuousAt W t₀:= (CP.mul continuousAt_const).add
    ((continuousAt_const.sub CP).mul continuousAt_const)
  refine ⟨W₀,CW,?_⟩
  have det₀:(W t₀).det≠0:=by rw [W₀,det_one];norm_num
  have CD:ContinuousAt (fun t=>(W t).det) t₀:= (continuous_id.matrix_det).continuousAt.comp CW
  have V:=CD.tendsto.eventually_ne det₀
  filter_upwards [V,actual_local_rank H hH t₀ D c r hr G₀] with t hd ht
  have F:∀i,((hH t).eigenvalues i:ℂ)∉sphere c r:=(physical_contour_free_iff (hH t) c r).mp ht.1
  have I:=actual_idempotent (hH t) c r hr F
  have S:=actual_selfadjoint (hH t) c r hr F
  have U:=isUnit_iff_ne_zero.mpr hd
  exact ⟨ht.1,U,Matrix.mul_nonsing_inv _ U,Matrix.nonsing_inv_mul _ U,
    actual_direct_similarity _ _ I I₀ U,actual_direct_metric _ _ I I₀ S S₀,ht.2⟩

lemma actual_frame_slope(P:ℝ→Mat J)(P₀ D:Mat J)(t:ℝ)(dP:HasDerivAt P D t):
    HasDerivAt (fun x=>directFrame (P x) P₀) (D*(P₀+P₀-1)) t:=by
  have A:= (dP.mul (hasDerivAt_const (x:=t) (c:=P₀))).add
    (((hasDerivAt_const (x:=t) (c:=(1:Mat J))).sub dP).mul
      (hasDerivAt_const (x:=t) (c:=1-P₀)))
  simp only [mul_zero,add_zero,zero_sub,sub_zero] at A
  have E:D*P₀+(-D)*(1-P₀)=D*(P₀+P₀-1):=by noncomm_ring
  rw [E] at A
  exact A

#print axioms actual_direct_similarity
#print axioms actual_direct_metric
#print axioms actual_local_cluster_frame
#print axioms actual_frame_slope
end AdS5CFT4.SUSY.Riesz
