import AdS5CFT4.Gauge.NullAxionConnection
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Matrix Real Filter Set
open scoped Topology
def coeffD(L Q z:ℝ)(k a b:I):ℝ:=
    (delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0)/z^2-
      Q/L^2*delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)
theorem actual_coeff_jet {L Q z:ℝ}(hz:0<z)(k a b:I):
    HasDerivAt (fun r=>coeff L Q r k a b) (coeffD L Q z k a b) z:=by
  unfold coeff coeffD
  let S:=delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0
  have A:=((hasDerivAt_const z (-S)).div (hasDerivAt_id' z) hz.ne')
  have B:=((hasDerivAt_id' z).const_mul Q).div_const (L^2)
  have C:= (B.mul_const (delta k 2)).mul_const (delta a 0*delta b 1+delta b 0*delta a 1)
  apply (A.sub C).congr_deriv
  simp [S]
theorem real_connection_jet {L Q z:ℝ}(hl:0<L)(hz:0<z)(k a b:I):
    HasDerivAt (fun r=>Γ L Q r k a b) (coeffD L Q z k a b) z:=by
  apply (actual_coeff_jet hz k a b).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with r hr
  exact actual_connection hl hr k a b
theorem actual_conn_partial {L Q z:ℝ}(hl:0<L)(hz:0<z)(j k a b:I):
    coordD (fun r=>Γ L Q r k a b) z j=delta j 0*coeffD L Q z k a b:=by
  unfold coordD delta
  split_ifs <;>simp [(real_connection_jet hl hz k a b).deriv]
def traceΓ(L Q z:ℝ)(a:I):ℝ:=∑k:I,Γ L Q z k a k
theorem actual_trace {L Q z:ℝ}(hl:0<L)(hz:0<z)(a:I):
    traceΓ L Q z a= -5/z*delta a 0:=by
  unfold traceΓ
  simp_rw [actual_connection hl hz]
  fin_cases a <;>norm_num [coeff,eta,delta,Fin.sum_univ_succ] <;>ring
theorem trace_jet {L Q z:ℝ}(hl:0<L)(hz:0<z)(a:I):
    HasDerivAt (fun r=>traceΓ L Q r a) (5/z^2*delta a 0) z:=by
  have A:=(((hasDerivAt_const z (-5:ℝ)).div (hasDerivAt_id' z) hz.ne').mul_const (delta a 0))
  apply (A.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with r hr
  exact actual_trace hl hr a
theorem trace_partial {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    coordD (fun r=>traceΓ L Q r a) z b=delta b 0*(5/z^2*delta a 0):=by
  by_cases E:b=0 <;>simp [coordD,delta,E,(trace_jet hl hz a).deriv]
#print axioms actual_conn_partial
#print axioms trace_partial
end AdS5CFT4.Gauge.NullAxion
