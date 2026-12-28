import AdS5CFT4.Moduli.D3EllipsoidCoordinates
/-! Exact diagonal SL6 scalar uplift as a genuine metric pullback of
the confocal ellipsoid D3 harmonic candidate. This is an identity
for the original ten-dimensional D3 ansatz, with independently chosen
positive axes; field equations and the harmonic/source condition
are separate from this metric identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset
open scoped BigOperators
def metric5 (L:ℝ)(a:R6)(r:ℝ)(v w:FourTangent)(dr dR:ℝ):ℝ:=
    (q a r/L^2)*minkowski4 v w+(L*r/q a r)^2*dr*dR
def uplift (L:ℝ)(a:R6)(r:ℝ)(u u' u'':R6)(v w:FourTangent)(dr dR:ℝ):ℝ:=
    sqrt (delta a r u)*metric5 L a r v w dr dR+
      L^2/sqrt (delta a r u)*(∑i:Fin 6,(eig a r i)⁻¹*u' i*u'' i)
def actualD3Metric (L:ℝ)(a:R6)(r:ℝ)(u u' u'':R6)(v w:FourTangent)(dr dR:ℝ):ℝ:=
    d3MetricPair (rawH L a r u) v w
      (WithLp.toLp 2 (velocity a r dr u u'))
      (WithLp.toLp 2 (velocity a r dR u u''))
theorem actual_radial_coefficient {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u):
    sqrt (rawH L a r u)*r^2*shape a r u=
      sqrt (delta a r u)*(L*r/q a r)^2:=by
  rw [rawH_sqrt lp an rp un]
  have qp:=q_pos a r
  have dp:=delta_pos an rp un
  have sp:=shape_pos an rp un
  have d:=sqrt_pos.2 dp
  have eq:shape a r u=delta a r u/q a r:=by rw [delta_shape];field_simp [qp.ne']
  rw [eq,←sq_sqrt dp.le]
  field_simp [qp.ne',d.ne'] <;>ring_nf <;>rw [sqrt_sq d.le]
theorem actual_internal_coefficient {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u)(i:Fin 6):
    sqrt (rawH L a r u)*axis a r i=
      L^2/sqrt (delta a r u)*(eig a r i)⁻¹:=by
  rw [rawH_sqrt lp an rp un,eig]
  field_simp [(q_pos a r).ne',(axis_pos an rp i).ne',(sqrt_pos.2 (delta_pos an rp un)).ne']
theorem actual_parallel_coefficient {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u):
    (sqrt (rawH L a r u))⁻¹=sqrt (delta a r u)*q a r/L^2:=by
  rw [rawH_sqrt lp an rp un]
  field_simp [lp.ne',(q_pos a r).ne',(sqrt_pos.2 (delta_pos an rp un)).ne'] <;>ring
/-- Full ten-dimensional bilinear pullback for arbitrary two
physical tangents, not just diagonal metric entries on a circle. -/
theorem actual_metric_pullback {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u)
    (u' u'':R6)(v w:FourTangent)(dr dR:ℝ)(tu:Tangent u u')(tU:Tangent u u''):
    actualD3Metric L a r u u' u'' v w dr dR=uplift L a r u u' u'' v w dr dR:=by
  have ineq:inner ℝ (WithLp.toLp 2 (velocity a r dr u u') : D3Transverse)
      (WithLp.toLp 2 (velocity a r dR u u''))=
      ∑i:Fin 6,velocity a r dr u u' i*velocity a r dR u u'' i:=by
    rw [PiLp.inner_apply];simp [Real.inner_apply,mul_comm]
  unfold actualD3Metric d3MetricPair uplift metric5
  rw [ineq,actual_euclidean_pair an rp dr dR u u' u'' tu tU,actual_parallel_coefficient lp an rp un,mul_add,mul_add]
  have H: sqrt (rawH L a r u)*(∑i:Fin 6,axis a r i*u' i*u'' i)=
      L^2/sqrt (delta a r u)*(∑i:Fin 6,(eig a r i)⁻¹*u' i*u'' i):=by
    rw [mul_sum,mul_sum];apply sum_congr rfl;intro i _
    calc _=(sqrt (rawH L a r u)*axis a r i)*u' i*u'' i:=by ring
      _=_:=by rw [actual_internal_coefficient lp an rp un];ring
  have F:=congrArg (fun x:ℝ=>x*dr*dR) (actual_radial_coefficient lp an rp un)
  linarith only [F,H,show
    sqrt (rawH L a r u)*(r^2*dr*dR*shape a r u)=
      (sqrt (rawH L a r u)*r^2*shape a r u)*dr*dR by ring,show
    sqrt (delta a r u)*((L*r/q a r)^2*dr*dR)=
      (sqrt (delta a r u)*(L*r/q a r)^2)*dr*dR by ring,show
    sqrt (delta a r u)*q a r/L^2*minkowski4 v w=
      sqrt (delta a r u)*(q a r/L^2*minkowski4 v w) by ring]

#print axioms actual_radial_coefficient
#print axioms actual_internal_coefficient
#print axioms actual_metric_pullback
end AdS5CFT4.Moduli.Ellipsoid
