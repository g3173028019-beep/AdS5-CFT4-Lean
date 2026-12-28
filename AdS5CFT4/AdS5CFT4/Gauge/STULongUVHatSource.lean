import AdS5CFT4.Gauge.STULongUVMatter
/-! Factor the physical BF/massless breathing falloff t²
from its value and velocity, while retaining metric and
dual electric variables. Subtract the exact leading v=r⁶ V
metric derivative before factoring the Cramer source. The
quotients of α−6 and γ−6 are supplied by actual STU polynomials. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvWeight(t:ℂ)(a:State15):State15:=
  ![a 0,a 1,a 2,t^2*a 3,t^2*a 4,t^2*a 5,t^2*a 6,t^2*a 7,t^2*a 8,
    a 9,a 10,a 11,a 12,a 13,a 14]
def uvHatQForce(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):ℂ:=
  J.Y0 i/J.C*(2*J.q i*mom F*(F.q i).val+J.q i^2*(t^2*(-4*F.b.val+2*(F.x i).val)-F.z.val))
def uvHatSource(J:HorCoeff)(A G t:ℂ)(F:FourierFields):TripleC where
  u:=12*J.Bp*F.s*F.b.val+(∑i:N,J.xp i*F.s*(F.x i).val)+
    A*mom F/J.C*F.v.val-(A-G)*F.s*F.z.val/2
  v:=12*J.Bp*mom F*F.b.val+(∑i:N,J.xp i*mom F*(F.x i).val)+
    t^2*(∑i:N,J.Y0 i*J.q i*(F.q i).dr)-G*F.s/J.A*F.v.val-(G-A)*mom F*F.t.val/2
  w:=24*J.Bp*F.b.dr+2*(∑i:N,J.xp i*(F.x i).dr)+
    2*J.D*(∑i:N,uvUForce J F i)-t^4*J.D*(∑i:N,uvHatQForce J t F i)+
    2*J.D*(F.s^2*F.z.val/J.A-(mom F)^2*F.t.val/J.C-
      2*F.s*mom F*F.v.val/(J.A*J.C))
def uvHatMetric(J:HorCoeff)(A G t s k:ℂ)(a:State15):TripleC:=
  horSolve J s (Complex.I*k) (uvHatSource J A G t (stateFields s k a))
def uvHatLift(t V:ℂ)(d:TripleC):TripleC:=⟨t^2*d.u,6*V+t^2*d.v,t^2*d.w⟩
theorem actual_uv_hat_source(J:HorCoeff)(A G t s k:ℂ)(a:State15)(ha:J.α=6+t^2*A)(hg:J.γ=6+t^2*G)
    (d:TripleC)(H:horLin J s (Complex.I*k) d=uvHatSource J A G t (stateFields s k a)):
    horLin J s (Complex.I*k) (uvHatLift t (a 1) d)=uvSource J t (stateFields s k (uvWeight t a)):=by
  have H0:=congrArg TripleC.u H
  have H1:=congrArg TripleC.v H
  have H2:=congrArg TripleC.w H
  apply triple_ext
  · simp only [horLin,uvHatLift]
    simp only [horLin] at H0
    unfold uvSource
    norm_num [uvWeight,stateFields,mom,Fin.sum_univ_three,ha,hg]
    norm_num [uvHatSource,stateFields,mom,Fin.sum_univ_three] at H0
    linear_combination t^2*H0
  · simp only [horLin,uvHatLift]
    simp only [horLin] at H1
    unfold uvSource
    norm_num [uvWeight,stateFields,mom,Fin.sum_univ_three,ha,hg]
    norm_num [uvHatSource,stateFields,mom,Fin.sum_univ_three] at H1
    linear_combination t^2*H1
  · simp only [horLin,uvHatLift]
    simp only [horLin] at H2
    unfold uvSource
    norm_num [uvWeight,stateFields,mom,Fin.sum_univ_three,uvUForce,uvQForce,ha,hg]
    norm_num [uvHatSource,stateFields,mom,Fin.sum_univ_three,uvUForce,uvHatQForce,ha,hg] at H2
    linear_combination t^2*H2
theorem actual_uv_hat_metric(J:HorCoeff)(A G t s k:ℂ)(a:State15)(ha:J.α=6+t^2*A)(hg:J.γ=6+t^2*G)
    (na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0):
    uvMetric J t s k (uvWeight t a)=uvHatLift t (a 1) (uvHatMetric J A G t s k a):=by
  symm;unfold uvMetric
  apply (hor_solve_iff _ _ _ _ _ na nc nd).mp
  apply actual_uv_hat_source J A G t s k a ha hg
  exact (hor_solve_iff _ _ _ _ _ na nc nd).mpr rfl
#print axioms actual_uv_hat_metric
end AdS5CFT4.Gauge.STULongDual
