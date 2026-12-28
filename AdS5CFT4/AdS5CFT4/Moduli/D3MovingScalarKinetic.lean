import AdS5CFT4.Moduli.D3MovingScalarDetCoeff
import AdS5CFT4.Moduli.D3MovingScalarSqrtLimit

/-! True principal quadratic DBI response for arbitrary independent
six scalar derivative variations about homogeneous finite velocity.
Time derivatives along motion and transverse to motion acquire
different inertial coefficients, but the same propagation cone. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Filter Real Set
open scoped Topology BigOperators
open ProbeGrad (Grad)

def physicalLag(T H v ε:ℝ)(Q:Grad):ℝ:=
    T*(H⁻¹-sqrt (-(ProbeGrad.actualMetric H 1 (perturbed v ε Q)).det))
def velocityLinear(T H v:ℝ)(Q:Grad):ℝ:=
    T*v*Q 0 0/sqrt (slowFactor H v)
def kineticQuad(T H v:ℝ)(Q:Grad):ℝ:=
    T/(2*(sqrt (slowFactor H v))^3)*((Q 0 0)^2-slowFactor H v*spaceAlong Q)+
    T/(2*sqrt (slowFactor H v))*(timeOrth Q-slowFactor H v*spaceOrth Q)

theorem original_Lag_eq {H:ℝ}(Hp:0<H)(T v ε:ℝ)(Q:Grad):
    physicalLag T H v ε Q=T/H*(1-sqrt (-(normMetric H v ε Q).det)):=by
  rw [physicalLag,true_physical_determinant Hp,sqrt_div' _ (sq_nonneg H),sqrt_sq Hp.le]
  ring

theorem actual_kinetic_coeff {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(T:ℝ)(Q:Grad):
    -T/H*(normRemainder H v 0 Q/(2*sqrt (slowFactor H v))-
     (-2*H*v*Q 0 0)^2/(8*(sqrt (slowFactor H v))^3))=kineticQuad T H v Q:=by
  rw [physical_quad_coeff sp,time_split]
  unfold kineticQuad
  let s:=slowFactor H v
  let w:=sqrt s
  have wp:0<w:=sqrt_pos.mpr sp
  have ws:w^2=s:=sq_sqrt sp.le
  change -T/H*((-H*((Q 0 0)^2+timeOrth Q)+H*spaceAlong Q+H*s*spaceOrth Q)/(2*w)-
    (-2*H*v*Q 0 0)^2/(8*w^3))=T/(2*w^3)*((Q 0 0)^2-s*spaceAlong Q)+
      T/(2*w)*(timeOrth Q-s*spaceOrth Q)
  field_simp [Hp.ne',wp.ne']
  unfold s slowFactor at ws ⊢
  ring_nf
  rw [ws]
  ring

theorem true_scalar_quadratic {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(T:ℝ)(Q:Grad):
    Tendsto (fun ε:ℝ=>(physicalLag T H v ε Q-physicalLag T H v 0 Q-ε*velocityLinear T H v Q)/ε^2)
      (𝓝[≠]0) (𝓝 (kineticQuad T H v Q)):=by
  have L:=(actual_sqrt_second sp (-2*H*v*Q 0 0)
    (fun ε=>normRemainder H v ε Q) (remainder_cont H v Q).continuousAt).const_mul (-T/H)
  rw [actual_kinetic_coeff Hp sp T Q] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hn
  have nz:ε≠0:=hn
  rw [original_Lag_eq Hp,original_Lag_eq Hp,literal_det_expansion sp,literal_det_expansion sp,
    physical_linear_coeff sp]
  unfold velocityLinear
  simp only [zero_mul,zero_pow (by decide:2≠0),add_zero]
  field_simp [Hp.ne',(sqrt_pos.mpr sp).ne',nz]
  ring

theorem true_scalar_linear {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(T:ℝ)(Q:Grad):
    HasDerivAt (fun ε=>physicalLag T H v ε Q) (velocityLinear T H v Q) 0:=by
  rw [hasDerivAt_iff_tendsto_slope]
  have E:Tendsto (fun ε:ℝ=>ε) (𝓝[≠]0) (𝓝 0):=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have L:=((true_scalar_quadratic Hp sp T Q).mul E).add_const (velocityLinear T H v Q)
  simp only [mul_zero,zero_add] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hn
  have nz:ε≠0:=hn
  unfold slope
  simp only [sub_zero,smul_eq_mul,vsub_eq_sub]
  field_simp [nz]
  ring

#print axioms true_scalar_quadratic
#print axioms true_scalar_linear
end AdS5CFT4.Moduli.MovingScalar
