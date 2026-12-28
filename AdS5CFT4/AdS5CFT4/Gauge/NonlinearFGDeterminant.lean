import AdS5CFT4.Gauge.NonlinearFGLogMetric
/-! Actual four-dimensional determinant polynomial with exact
quadratic coefficient at the identity. The cubic coefficient
is the Newton trace polynomial; the last coefficient is
the original determinant. This is a finite four-by-four
identity for arbitrary (not necessarily commuting) entries. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Finset Filter
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped BigOperators Topology
def c2(A:M):ℝ:=(A.trace^2-(A*A).trace)/2
def c3(A:M):ℝ:=(A.trace^3-3*A.trace*(A*A).trace+2*(A*A*A).trace)/6
set_option maxHeartbeats 1200000 in
theorem actual_det4_polynomial(A:M)(t:ℝ):
    (1+t•A).det=1+t*A.trace+t^2*c2 A+t^3*c3 A+t^4*A.det:=by
  unfold c2 c3
  rw [Matrix.det_succ_row_zero (1+t•A),Matrix.det_succ_row_zero A]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,Fin.sum_univ_four,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  norm_num [Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.succAbove,Fin.succ,
    Fin.castSucc,Fin.val_succ]
  ring
theorem c2_cont:Continuous c2:=by unfold c2;fun_prop
theorem c3_cont:Continuous c3:=by unfold c3;fun_prop
theorem actual_det_log_shape(h k ell:M)(L:ell.trace=0)(z:ℝ):
    (gPath h k ell z).det=1+z^2*h.trace+z^4*(k.trace+c2 (HPath h k ell z))+
      z^6*c3 (HPath h k ell z)+z^8*(HPath h k ell z).det:=by
  rw [(actual_metric_shapes h k ell z).1,actual_det4_polynomial]
  have H:(HPath h k ell z).trace=h.trace+z^2*k.trace:=by
    unfold HPath
    simp [Matrix.trace_add,Matrix.trace_smul,L]
  rw [H];ring
theorem actual_det_second_limit(h k ell:M)(L:ell.trace=0):
    Tendsto (fun z=>((gPath h k ell z).det-1-z^2*h.trace)/z^4)
      (𝓝[>] (0:ℝ)) (𝓝 (k.trace+c2 h)):=by
  have Z:=AdS5CFT4.Gauge.MarginalFG.plain_square_limit
  have C:=c2_cont.continuousAt.tendsto.comp (HPath_limit h k ell)
  have D:=c3_cont.continuousAt.tendsto.comp (HPath_limit h k ell)
  have E:Continuous (fun G:M=>G.det):=continuous_id.matrix_det
  have F:=E.continuousAt.tendsto.comp (HPath_limit h k ell)
  have J:=((C.const_add k.trace).add (Z.mul D)).add ((Z.pow 2).mul F)
  simp only [mul_zero,zero_mul,add_zero,zero_pow (by norm_num:2≠0)] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  rw [actual_det_log_shape h k ell L z]
  simp only [Function.comp_def]
  field_simp [zp0.ne'];ring
#print axioms actual_det4_polynomial
#print axioms actual_det_second_limit
end AdS5CFT4.Gauge.NonlinearFG
