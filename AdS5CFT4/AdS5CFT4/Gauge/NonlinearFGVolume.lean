import AdS5CFT4.Gauge.NonlinearFGDeterminant
import AdS5CFT4.Gauge.NonlinearFGAnomaly
/-! True metric volume coefficient from the exact determinant
polynomial and real square-root divided differences. Once the
radial Einstein equation fixes trace ell=0, the genuine FG
volume ratio has no explicit order-z⁴ log term. The pressure/
anomaly coefficient is not taken as a Jacobi premise. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (plain_square_limit)
open scoped BigOperators Topology
def volume(h k ell:M)(z:ℝ):ℝ:=sqrt (gPath h k ell z).det
theorem actual_volume_limit(h k ell:M):
    Tendsto (volume h k ell) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have D:Continuous (fun G:M=>G.det):=continuous_id.matrix_det
  change Tendsto (fun z=>sqrt (gPath h k ell z).det) _ _
  simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp
    (D.continuousAt.tendsto.comp (gPath_limit h k ell)))
theorem actual_det_first_limit(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>((gPath h k ell z).det-1)/z^2) (𝓝[>] (0:ℝ)) (𝓝 h.trace):=by
  have D:=((actual_det_second_limit h k ell L).mul plain_square_limit).add_const h.trace
  simp only [mul_zero,zero_add] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  field_simp [zp0.ne']
  <;>ring
theorem volume_squared {h k ell:M}{z:ℝ}(P:0≤(gPath h k ell z).det):
    (volume h k ell z)^2=(gPath h k ell z).det:=sq_sqrt P
theorem true_volume_first_limit(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>(volume h k ell z-1)/z^2) (𝓝[>] (0:ℝ)) (𝓝 (h.trace/2)):=by
  have V:=(actual_volume_limit h k ell).add_const 1
  have D:=(actual_det_first_limit h k ell L).div V (by norm_num : (1:ℝ)+1≠0)
  norm_num at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin,gPath_positive h k ell] with z zp P
  have zp0:0<z:=zp
  have VN:volume h k ell z+1≠0:=by unfold volume;positivity
  have E:=volume_squared P.le
  simp only [Pi.div_apply]
  rw [←E]
  field_simp [zp0.ne',VN];ring
theorem true_volume_second_limit(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>(volume h k ell z-1-z^2*h.trace/2)/z^4) (𝓝[>] (0:ℝ)) (𝓝 (vFourth h k)):=by
  have V:=(actual_volume_limit h k ell).add_const 1
  have nz:(1:ℝ)+1≠0:=by norm_num
  have A:=(actual_det_second_limit h k ell L).div V nz
  have B:=(((true_volume_first_limit h k ell L).const_mul (h.trace/2)).div V nz)
  have E:(k.trace+c2 h)/(1+1)-(h.trace/2*(h.trace/2))/(1+1)=vFourth h k:=by
    unfold c2 vFourth;ring
  have T:=A.sub B
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,gPath_positive h k ell] with z zp P
  have zp0:0<z:=zp
  have VN:volume h k ell z+1≠0:=by unfold volume;positivity
  have D:=volume_squared P.le
  simp only [Pi.div_apply]
  rw [←D]
  field_simp [zp0.ne',VN]
  <;>ring
#print axioms true_volume_second_limit
end AdS5CFT4.Gauge.NonlinearFG
