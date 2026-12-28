import AdS5CFT4.Gauge.STUDiffusionBetaJets
import AdS5CFT4.Moduli.STUStabilityCriterion
/-! The fixed-energy (equivalently fixed-pressure in the conformal
state) chemical-force susceptibility is the actual Schur quadratic
form from the independent STU Hessian. The derivative is of μ_i/T
and both entropy and charge directions vary constrained by dε=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real
open scoped BigOperators

def b1(x y:Vec)(i:Fin 3):ℝ:=(1-x i^2)*y i*invWeight x i
def b2(x:Vec)(i:Fin 3):ℝ:=x i*invWeight x i
theorem inverse_weight_one(x:Vec)(i:Fin 3):(1+x i^2)*invWeight x i=1:=by
  unfold invWeight
  field_simp
theorem partial_contraction1(α:ℝ)(x y:Vec):
    dot (drift α x y) (b1 x y)=zdiag x y+α*(2*weightedZ x y-zsum x y):=by
  have E(i:Fin 3):drift α x y i*b1 x y i=
      (1-x i^2)*(y i)^2+α*(2*x i*y i*invWeight x i-x i*y i):=by
    unfold drift b1 invWeight
    field_simp [show 1+x i^2≠0 by positivity]
    <;> ring
  unfold dot weightedZ zdiag zsum
  simp_rw [E]
  simp [Fin.sum_univ_three]
  ring
theorem partial_contraction2(α:ℝ)(x y:Vec):
    dot (drift α x y) (b2 x)=zsum x y+α*(2-tempFactor x):=by
  have E(i:Fin 3):drift α x y i*b2 x i=x i*y i+α*(1-invWeight x i):=by
    unfold drift b2 invWeight
    field_simp [show 1+x i^2≠0 by positivity]
    <;> ring
  unfold dot tempFactor zsum
  simp_rw [E]
  simp [Fin.sum_univ_three]
  ring

theorem actual_beta_pairing {x:Vec}(dp:0<tempFactor x)(y:Vec):
    dot (drift (-zsum x y/2) x y) (betaJet x y)=π/tempFactor x*schur x y:=by
  let α:ℝ:= -zsum x y/2
  have B:dot (drift α x y) (betaJet x y)=
      2*π/tempFactor x*(dot (drift α x y) (b1 x y) +
        (2*weightedZ x y/tempFactor x)*dot (drift α x y) (b2 x)):=by
    unfold dot betaJet b1 b2
    simp [Fin.sum_univ_three]
    ring
  change dot (drift α x y) (betaJet x y)=_
  rw [B,partial_contraction1,partial_contraction2]
  dsimp [α]
  unfold schur
  field_simp [dp.ne']
  <;> ring

def physicalChargeTangent(K s:ℝ)(x y:Vec):Vec:=fun i=>2*K*s*drift (-zsum x y/2) x y i
theorem actual_susceptibility_pairing {K s:ℝ}{x:Vec}(dp:0<tempFactor x)(y:Vec):
    dot (physicalChargeTangent K s x y) (betaJet x y)=2*K*s*π/tempFactor x*schur x y:=by
  have E:dot (physicalChargeTangent K s x y) (betaJet x y)=
      (2*K*s)*dot (drift (-zsum x y/2) x y) (betaJet x y):=by
    unfold physicalChargeTangent dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,actual_beta_pairing dp]
  ring
theorem isochoric_positive_susceptibility {K s:ℝ}{x:Vec}
    (kp:0<K)(sp:0<s)(dp:0<tempFactor x)
    (stab:x 0^2<2 ∧ x 0^2+x 1^2<2 ∧ 0<detPolynomial (fun i=>x i^2))
    (y:Vec)(yn:y≠0):
    0<dot (physicalChargeTangent K s x y) (betaJet x y):=by
  have hp:0<dot y y:=dot_self_positive yn
  have yp:0<posY y:=by simpa [posY,dot,Fin.sum_univ_three,pow_two] using hp
  have H:0<schur x y:=(schur_PD_criterion x).mpr stab y yp
  rw [actual_susceptibility_pairing dp]
  exact mul_pos (by positivity) H
#print axioms actual_beta_pairing
#print axioms actual_susceptibility_pairing
#print axioms isochoric_positive_susceptibility
end AdS5CFT4.Gauge.STUDC
