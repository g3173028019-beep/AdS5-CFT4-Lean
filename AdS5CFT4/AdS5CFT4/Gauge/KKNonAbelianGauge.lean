import AdS5CFT4.Gauge.KKNonAbelianBracket
/-! True x-dependent SO(6) reparametrization of the fibre Y→O(x)Y.
Actual coordinate derivative of the rotated internal point and
connection inhomogeneous term make the original DY transform
homogeneously; metric invariance is an ordinary finite-dimensional
identity, not just a stated gauge symmetry of the reduced action. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def sourceGauge(O J A:Mat):Mat:=O*A*Oᵀ-J*Oᵀ
def rotatedTangent(O J:Mat)(y u:Vec):Vec:=action O u+action J y
def covDy(A:Mat)(y u:Vec):Vec:=u+action A y

theorem actual_rotate_jet {O:ℝ→Mat}{y:ℝ→Vec}{O0 J:Mat}{y0 u:Vec}{t:ℝ}
    (Ho:∀i j,HasDerivAt (fun t=>O t i j) (J i j) t)
    (Hy:∀i,HasDerivAt (fun t=>y t i) (u i) t)(h0:O t=O0)(hy0:y t=y0)(i:I):
    HasDerivAt (fun t=>action (O t) (y t) i) (rotatedTangent O0 J y0 u i) t:=by
  unfold action Matrix.mulVec dotProduct rotatedTangent
  simp only [Pi.add_apply,action,Matrix.mulVec,dotProduct]
  have K:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(Ho i j).fun_mul (Hy j))
  apply K.congr_deriv
  rw [h0,hy0,Finset.sum_add_distrib]
  ring
theorem actual_DY_covariance(O J A:Mat)(y u:Vec)(h:Oᵀ*O=1):
    covDy (sourceGauge O J A) (action O y) (rotatedTangent O J y u)=action O (covDy A y u):=by
  have E:action Oᵀ (action O y)=y:=by
    rw [←action_mul,h]
    unfold action
    simp
  unfold covDy sourceGauge rotatedTangent
  simp only [action_sub,action_mul,action_add,E]
  abel

theorem actual_angle_dot_invariant(O:Mat)(h:Oᵀ*O=1)(u v:Vec):
    dot (action O u) (action O v)=dot u v:=by
  change (O*ᵥu) ⬝ᵥ (O*ᵥv)=u ⬝ᵥ v
  have J:=Matrix.dotProduct_transpose_mulVec O v (O*ᵥu)
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.dotProduct_comm v u] at J
  exact J.symm

theorem actual_unit_source_rotation(O:Mat)(h:Oᵀ*O=1){y:Vec}(hy:unit y):unit (action O y):=by
  unfold unit at *
  rwa [actual_angle_dot_invariant O h]
theorem actual_angle_covariant_metric(O J A:Mat)(h:Oᵀ*O=1)(y u v:Vec):
    dot (covDy (sourceGauge O J A) (action O y) (rotatedTangent O J y u))
      (covDy (sourceGauge O J A) (action O y) (rotatedTangent O J y v))=
      dot (covDy A y u) (covDy A y v):=by
  rw [actual_DY_covariance O J A y u h,actual_DY_covariance O J A y v h,actual_angle_dot_invariant O h]
#print axioms actual_rotate_jet
#print axioms actual_DY_covariance
#print axioms actual_angle_covariant_metric
end AdS5CFT4.Gauge.KKNonAbelian
