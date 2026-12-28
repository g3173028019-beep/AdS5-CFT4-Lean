import AdS5CFT4.Gauge.STUDiffusionInverse
/-! Actual bilinear fixed-energy force response. No symmetry input
taken: derivatives of the measured μ_i/T and exact state chart yield
Onsager-compatible susceptibility symmetry. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real
open scoped BigOperators

def zpair(x y z:Vec):ℝ:=∑i:Fin 3,(1-x i^2)*y i*z i

theorem bilinear_contraction1(α:ℝ)(x y z:Vec):
    dot (drift α x y) (b1 x z)=zpair x y z+α*(2*weightedZ x z-zsum x z):=by
  have E(i:Fin 3):drift α x y i*b1 x z i=
      (1-x i^2)*y i*z i+α*(2*x i*z i*invWeight x i-x i*z i):=by
    unfold drift b1 invWeight
    field_simp [show 1+x i^2≠0 by positivity]
    <;>ring
  unfold dot weightedZ zpair zsum
  simp_rw [E]
  simp [Fin.sum_univ_three]
  ring

theorem actual_beta_bilinear {x:Vec}(dp:0<tempFactor x)(y z:Vec):
    dot (isochoricDrift x y) (betaJet x z)=
      π/tempFactor x*(2*zpair x y z+zsum x y*zsum x z):=by
  let α:ℝ:= -zsum x y/2
  have B:dot (drift α x y) (betaJet x z)=
      2*π/tempFactor x*(dot (drift α x y) (b1 x z) +
        (2*weightedZ x z/tempFactor x)*dot (drift α x y) (b2 x)):=by
    unfold dot betaJet b1 b2
    simp [Fin.sum_univ_three]
    ring
  change dot (drift α x y) (betaJet x z)=_
  rw [B,bilinear_contraction1,partial_contraction2]
  dsimp [α]
  field_simp [dp.ne']
  <;>ring

theorem betaResponse_bilinear {x:Vec}(dp:0<tempFactor x)(u v:Vec):
    dot u (betaResponse x v)=
      π/tempFactor x*(2*zpair x (inverseDrift x u) (inverseDrift x v)+
        zsum x (inverseDrift x u)*zsum x (inverseDrift x v)):=by
  have H:=actual_beta_bilinear dp (inverseDrift x u) (inverseDrift x v)
  rw [isochoric_right_inverse dp u] at H
  exact H
theorem betaResponse_symmetric {x:Vec}(dp:0<tempFactor x)(u v:Vec):
    dot u (betaResponse x v)=dot v (betaResponse x u):=by
  rw [betaResponse_bilinear dp,betaResponse_bilinear dp]
  congr 1
  unfold zpair
  simp [Fin.sum_univ_three]
  ring

theorem betaResponse_zero(x:Vec):betaResponse x 0=0:=by
  funext i
  simp [betaResponse,betaJet,inverseDrift,weightedZ]
theorem betaResponse_scale(x u:Vec)(a:ℝ):
    betaResponse x (fun i=>a*u i)=fun i=>a*betaResponse x u i:=by
  funext i
  unfold betaResponse betaJet inverseDrift weightedZ
  simp [Fin.sum_univ_three]
  ring
theorem betaResponse_add(x u v:Vec):
    betaResponse x (fun i=>u i+v i)=fun i=>betaResponse x u i+betaResponse x v i:=by
  funext i
  unfold betaResponse betaJet inverseDrift weightedZ
  simp [Fin.sum_univ_three]
  ring
#print axioms actual_beta_bilinear
#print axioms betaResponse_symmetric
#print axioms betaResponse_scale
#print axioms betaResponse_add
end AdS5CFT4.Gauge.STUDC
