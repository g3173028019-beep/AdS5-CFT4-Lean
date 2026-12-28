import AdS5CFT4.SUSY.RieszKatoGenerator
/-! Genuine curvature of the projected covariant derivative on an isolated
cluster's state bundle, written in ambient measured Hilbert coordinates.
Columns of the section matrix are states. Mixed partial equality of the
section is an explicit smoothness hypothesis, not an assumption on an
individual eigenvector in a degenerate cluster. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def clusterCurvature(P X Y:Mat J):Mat J:=P*(X*Y-Y*X)*P

structure ClusterSectionJet(J:Type*) [Fintype J][DecidableEq J] where
  state:ℝ→ℝ→Mat J
  dx:ℝ→Mat J
  dy:ℝ→Mat J
  mixed:Mat J
  xActual:HasDerivAt (fun x=>state x 0) (dx 0) 0
  yActual:HasDerivAt (fun y=>state 0 y) (dy 0) 0
  xMixed:HasDerivAt dy mixed 0
  yMixed:HasDerivAt dx mixed 0

theorem curvature_antiHermitian(P X Y:Mat J)(hP:star P=P)(hX:star X=X)(hY:star Y=Y):
    star (clusterCurvature P X Y)= -clusterCurvature P X Y:=by
  unfold clusterCurvature
  simp only [star_mul,star_sub,hP,hX,hY]
  noncomm_ring

theorem curvature_projects(P X Y:Mat J)(I:P*P=P):
    P*clusterCurvature P X Y=clusterCurvature P X Y ∧
    clusterCurvature P X Y*P=clusterCurvature P X Y:=by
  unfold clusterCurvature
  constructor
  · rw [←mul_assoc,←mul_assoc,I]
  · rw [mul_assoc,I]

theorem actual_projected_commutator(P:ℝ→ℝ→Mat J)(Pₓ Pᵧ:Mat J)
    (dX:HasDerivAt (fun x=>P x 0) Pₓ 0)(dY:HasDerivAt (fun y=>P 0 y) Pᵧ 0)
    (I:P 0 0*P 0 0=P 0 0)(Tx:P 0 0*Pₓ*P 0 0=0)(Ty:P 0 0*Pᵧ*P 0 0=0)
    (s:ClusterSectionJet J)
    (Sx:∀ᶠ x in 𝓝 0,P x 0*s.state x 0=s.state x 0)
    (Sy:∀ᶠ y in 𝓝 0,P 0 y*s.state 0 y=s.state 0 y):
    let DX:=Pₓ*s.dy 0+P 0 0*s.mixed
    let DY:=Pᵧ*s.dx 0+P 0 0*s.mixed
    HasDerivAt (fun x=>P x 0*s.dy x) DX 0 ∧
    HasDerivAt (fun y=>P 0 y*s.dx y) DY 0 ∧
    P 0 0*DX-P 0 0*DY=clusterCurvature (P 0 0) Pₓ Pᵧ*s.state 0 0:=by
  dsimp only
  refine ⟨dX.mul s.xMixed,dY.mul s.yMixed,?_⟩
  have A:=((dX.mul s.xActual).congr_of_eventuallyEq (Sx.mono fun x h=>h.symm)).unique s.xActual
  have B:=((dY.mul s.yActual).congr_of_eventuallyEq (Sy.mono fun y h=>h.symm)).unique s.yActual
  have C:=Sx.self_of_nhds
  have hX:P 0 0*Pₓ*s.dy 0=P 0 0*Pₓ*Pᵧ*s.state 0 0:=by
    calc
      _=P 0 0*Pₓ*(Pᵧ*s.state 0 0+P 0 0*s.dy 0):=by rw [B]
      _=P 0 0*Pₓ*Pᵧ*s.state 0 0+(P 0 0*Pₓ*P 0 0)*s.dy 0:=by noncomm_ring
      _=_:=by rw [Tx,zero_mul,add_zero]
  have hY:P 0 0*Pᵧ*s.dx 0=P 0 0*Pᵧ*Pₓ*s.state 0 0:=by
    calc
      _=P 0 0*Pᵧ*(Pₓ*s.state 0 0+P 0 0*s.dx 0):=by rw [A]
      _=P 0 0*Pᵧ*Pₓ*s.state 0 0+(P 0 0*Pᵧ*P 0 0)*s.dx 0:=by noncomm_ring
      _=_:=by rw [Ty,zero_mul,add_zero]
  calc
    _=P 0 0*Pₓ*s.dy 0-P 0 0*Pᵧ*s.dx 0:=by noncomm_ring
    _=_:=by
      rw [hX,hY]
      unfold clusterCurvature
      rw [Matrix.mul_assoc _ (P 0 0) (s.state 0 0),C]
      noncomm_ring

#print axioms curvature_antiHermitian
#print axioms curvature_projects
#print axioms actual_projected_commutator
end AdS5CFT4.SUSY.Riesz
