import AdS5CFT4.Perturbative.TorusC111Termwise
import AdS5CFT4.Perturbative.TorusC111LaplacianSum
/-! The actual hyperbolic Laplacian of the genuine worldsheet
C111 graph is 6 E3, using independently established local
uniform absolute dominance for both derivatives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open scoped UpperHalfPlane

theorem termwise_laplacian_jet(z:ℍ)(p:Labels×Labels):
    laplaceSummand z p=z.im^2*((pairJet false z p z.re).second+
      (pairJet true z p z.im).second):=by
  unfold laplaceSummand hyperLaplacian
  rw [pairJet_x z p,pairJet_y z p]
  have X:=pairJet_second_actual false z p
  have Y:=pairJet_second_actual true z p
  change deriv (deriv fun t=>(pairJet false z p t).value) z.re=_ at X
  change deriv (deriv fun t=>(pairJet true z p t).value) z.im=_ at Y
  rw [X,Y]
  try rfl

theorem actual_laplacian_termwise(z:ℍ):
    hyperLaplacian pairGraph z.re z.im=∑' p,laplaceSummand z p:=by
  unfold hyperLaplacian
  rw [axisSum_x z,axisSum_y z]
  have X:=axisSum_second false z
  have Y:=axisSum_second true z
  change deriv (deriv (axisSum0 false z)) z.re=_ at X
  change deriv (deriv (axisSum0 true z)) z.im=_ at Y
  rw [X,Y]
  try rfl
  have A:Summable (fun p=>(pairJet false z p z.re).second):=
    pairJet_second_summable z false _ (axis_center_mem false z)
  have B:Summable (fun p=>(pairJet true z p z.im).second):=
    pairJet_second_summable z true _ (axis_center_mem true z)
  change z.im^2*((∑' p,(pairJet false z p z.re).second)+(∑' p,(pairJet true z p z.im).second))=_
  rw [←A.tsum_add B,←tsum_mul_left]
  exact tsum_congr fun p=>(termwise_laplacian_jet z p).symm

def e3(z:ℍ):ℝ:=(z.im/Real.pi)^3*e3Raw z

theorem actual_C111_laplacian(z:ℍ):
    hyperLaplacian pairGraph z.re z.im=6*e3 z:=by
  rw [actual_laplacian_termwise,laplaceSummand_sum,e3]
  ring

theorem pairGraph_measured(z:ℍ):
    (pairGraph z.re z.im:ℂ)=∫ x,(green z x)^3 ∂cell:=by
  rw [pairGraph_eq,actual_c111]

#print axioms actual_laplacian_termwise
#print axioms actual_C111_laplacian
#print axioms pairGraph_measured
end AdS5CFT4.Perturbative.Torus
