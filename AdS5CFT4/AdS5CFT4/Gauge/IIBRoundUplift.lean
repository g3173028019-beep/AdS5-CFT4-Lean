import AdS5CFT4.Gauge.IIBRoundRicci
/-! Exact universal IIB product specialization with the internal
stereographic metric, not an abstract round-Ricci assumption. A
literal oriented inverse scale gives the round orthonormal frame;
actual internal volume is the already checked Cartesian sphere
density. Every arbitrary regular external Einstein metric therefore
fits the same local self-dual five-form equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.Round
open Matrix Real Set
open scoped BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

theorem frame_scale_pos {L:ℝ}(lp:0<L)(y:X):0<RR.den y/(2*L):=
  div_pos (RR.den_pos y) (by positivity)

def internalFrame(L:ℝ)(lp:0<L)(y:X):OrientedFrame ((patch L lp).g y) 1 where
  E:=(RR.den y/(2*L))•(1:M)
  orient:=by
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_pos (frame_scale_pos lp y) _
  isometry:=by
    unfold pull patch metric w
    simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
    have Q:(RR.den y/(2*L))*((2*L/RR.den y)^2)*(RR.den y/(2*L))=1:=by
      field_simp [lp.ne',(RR.den_pos y).ne']
    -- scalar associativity is explicit; no numerical frame approximations.
    rw [show RR.den y/(2*L)*((2*L/RR.den y)^2*(RR.den y/(2*L)))=1 by
      rw [←mul_assoc,Q],one_smul]

theorem actual_round_volume {L:ℝ}(lp:0<L)(y:X):
    volume (patch L lp) y=RR.stereographicDensity L y:=by
  have D:0<(metric L y).det:=by
    simp [metric,Matrix.det_smul,Matrix.det_one,(w_pos lp y)]
  unfold volume
  change sqrt |(metric L y).det|=_
  rw [abs_of_pos D,actual_round_metric]
  exact stereographic_volume lp y

theorem round_field_differentiable {L:ℝ}(lp:0<L)(y:X)(i j:I):
    DifferentiableAt ℝ (fun x=>(patch L lp).g x i j) y:=by
  change DifferentiableAt ℝ (fun x=>metric L x i j) y
  unfold metric w
  simp only [Matrix.smul_apply,smul_eq_mul]
  unfold RR.den RR.δdot
  fun_prop (disch:=exact (RR.den_pos y).ne')

theorem actual_round_uplift(A:Patch)(x:X)(ha:x∈A.U)
    (E:OrientedFrame (A.g x) flat5){L:ℝ}(lp:0<L)(y:X)
    (dA:∀i j,DifferentiableAt ℝ (fun z=>A.g z i j) x):
    (tenEinstein A (patch L lp) (x,y) E.E (internalFrame L lp y).E L ↔
      externalEinstein A x L) ∧
    HodgePair (F5 (4/L)) (F5 (4/L)) ∧
    extDeriv (actualF5 A (patch L lp) (4/L)) (x,y)=0 ∧
    actualF5 A (patch L lp) (4/L) (x,y) (leftVec E.E)=-(4/L) ∧
    actualF5 A (patch L lp) (4/L) (x,y) (rightVec (internalFrame L lp y).E)=4/L:=
  pure_gravity_product A (patch L lp) (x,y) ha (by trivial) E (internalFrame L lp y) lp
    (actual_round_internal lp y) dA (round_field_differentiable lp y)

#print axioms actual_round_volume
#print axioms actual_round_uplift
end AdS5CFT4.Gauge.IIBProduct.Round
