import AdS5CFT4.Gauge.STUDiffusionSusceptibility
/-! No hidden coordinate restriction in the isochoric charge tangent.
The fixed-energy requirement fixes α, and positive temperature makes
the exact linear map y↦δj/s invertible. Sherman–Morrison denominator
is the actual thermodynamic tempFactor, not a determinant assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU
open scoped BigOperators

def isochoricDrift(x y:Vec):Vec:=drift (-zsum x y/2) x y
def inverseDrift(x u:Vec):Vec:=fun i=>(u i+x i*weightedZ x u/tempFactor x)*invWeight x i

theorem weightedX_sum(x:Vec): (∑i:Fin 3,(x i)^2*invWeight x i)=2-tempFactor x:=by
  have E(i:Fin 3):(x i)^2*invWeight x i=1-invWeight x i:=by
    unfold invWeight
    field_simp [show 1+x i^2≠0 by positivity]
    <;>ring
  unfold tempFactor
  simp_rw [E]
  simp [Fin.sum_univ_three]
  ring
theorem inverseDrift_zsum {x:Vec}(dp:0<tempFactor x)(u:Vec):
    zsum x (inverseDrift x u)=2*weightedZ x u/tempFactor x:=by
  have E:zsum x (inverseDrift x u)=weightedZ x u+
      weightedZ x u/tempFactor x*(∑i:Fin 3,x i^2*invWeight x i):=by
    unfold zsum inverseDrift weightedZ
    simp [Fin.sum_univ_three]
    ring
  rw [E,weightedX_sum]
  field_simp [dp.ne']
  <;>ring
theorem isochoric_right_inverse {x:Vec}(dp:0<tempFactor x)(u:Vec):
    isochoricDrift x (inverseDrift x u)=u:=by
  funext i
  unfold isochoricDrift drift
  rw [inverseDrift_zsum dp]
  unfold inverseDrift
  have E:(1+x i^2)*((u i+x i*weightedZ x u/tempFactor x)*invWeight x i)=
      u i+x i*weightedZ x u/tempFactor x:=by rw [mul_left_comm,inverse_weight_one,mul_one]
  rw [E]
  ring

theorem drift_weightedZ(x y:Vec):
    weightedZ x (isochoricDrift x y)=zsum x y*tempFactor x/2:=by
  have E:weightedZ x (isochoricDrift x y)=zsum x y-
      zsum x y/2*(∑i:Fin 3,x i^2*invWeight x i):=by
    have T(i:Fin 3):x i*isochoricDrift x y i*invWeight x i=
        x i*y i-zsum x y/2*(x i^2*invWeight x i):=by
      unfold isochoricDrift drift invWeight
      field_simp [show 1+x i^2≠0 by positivity]
      <;>ring
    unfold weightedZ
    simp_rw [T]
    simp [zsum,Fin.sum_univ_three]
    ring
  rw [E,weightedX_sum]
  ring

theorem isochoric_left_inverse {x:Vec}(dp:0<tempFactor x)(y:Vec):
    inverseDrift x (isochoricDrift x y)=y:=by
  funext i
  unfold inverseDrift
  rw [drift_weightedZ]
  unfold isochoricDrift drift invWeight
  field_simp [dp.ne',show 1+x i^2≠0 by positivity]
  <;>ring

def betaResponse(x u:Vec):Vec:=betaJet x (inverseDrift x u)
theorem betaResponse_positive {x:Vec}(dp:0<tempFactor x)
    (stab:x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2))
    (u:Vec)(un:u≠0):0<dot u (betaResponse x u):=by
  have yn:inverseDrift x u≠0:=by
    intro e
    have H:=isochoric_right_inverse dp u
    rw [e] at H
    have Z:isochoricDrift x 0=0:=by
      funext i;simp [isochoricDrift,drift,zsum]
    exact un (H.symm.trans Z)
  have eq:=isochoric_right_inverse dp u
  have yp:0<posY (inverseDrift x u):=by simpa [dot,posY,Fin.sum_univ_three,pow_two] using dot_self_positive yn
  have H:0<dot (isochoricDrift x (inverseDrift x u)) (betaJet x (inverseDrift x u)):=by
    unfold isochoricDrift
    rw [actual_beta_pairing dp]
    exact mul_pos (div_pos Real.pi_pos dp) ((schur_PD_criterion x).mpr stab _ yp)
  rwa [eq] at H
#print axioms isochoric_right_inverse
#print axioms isochoric_left_inverse
#print axioms betaResponse_positive
end AdS5CFT4.Gauge.STUDC
