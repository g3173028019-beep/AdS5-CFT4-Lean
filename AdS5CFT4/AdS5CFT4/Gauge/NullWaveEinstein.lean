import AdS5CFT4.Gauge.NullWaveMetric
/-! The true FG pp-wave Ricci tensor uses actual derivatives
of the original Levi-Civita connection. The μz⁴ term is
a normalizable vacuum Einstein mode in AdS dimension five. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Matrix Real Set Filter
open scoped Topology

def coeffD (μ z:ℝ)(k a b:I):ℝ:=
  (delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0)/z^2
  -3*μ*z^2*delta k 0*delta a 1*delta b 1
  -6*μ*z^2*delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)
theorem coeff_jet {μ z:ℝ}(zp:0<z)(k a b:I):
    HasDerivAt (fun t=>coeff μ t k a b) (coeffD μ z k a b) z:=by
  unfold coeff coeffD
  let c:=delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0
  let d:=delta k 0*delta a 1*delta b 1
  let e:=delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)
  have A:=((hasDerivAt_const z (-c)).fun_div (hasDerivAt_id' z) zp.ne')
  have B:=((hasDerivAt_pow 3 z).const_mul μ).mul_const (delta k 0) |>.mul_const (delta a 1) |>.mul_const (delta b 1)
  have C:=((hasDerivAt_pow 3 z).const_mul (2*μ)).mul_const (delta k 2) |>.mul_const (delta a 0*delta b 1+delta b 0*delta a 1)
  apply ((A.fun_sub B).fun_sub C).congr_deriv
  dsimp [c]
  field_simp [zp.ne'] <;>ring
theorem conn_jet {L μ z:ℝ}(lp:0<L)(zp:0<z)(k a b:I):
    HasDerivAt (fun t=>actualConnection L μ t k a b) (coeffD μ z k a b) z:=by
  apply (coeff_jet zp k a b).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds zp] with t ht
  exact actual_connection lp ht k a b

theorem conn_partial {L μ z:ℝ}(lp:0<L)(zp:0<z)(j k a b:I):
    coordD (fun t=>actualConnection L μ t k a b) z j=delta j 0*coeffD μ z k a b:=by
  unfold coordD delta
  split_ifs <;>simp [(conn_jet lp zp k a b).deriv]
theorem trace_coeff {μ z:ℝ}(a:I):
    (∑k:I,coeff μ z k a k)= -5/z*delta a 0:=by
  fin_cases a <;>norm_num [Fin.sum_univ_succ,coeff,eta,delta] <;>ring
def traceConn (L μ z:ℝ)(a:I):ℝ:=∑k:I,actualConnection L μ z k a k
theorem actual_trace {L μ z:ℝ}(lp:0<L)(zp:0<z)(a:I):
    traceConn L μ z a= -5/z*delta a 0:=by
  unfold traceConn
  simp_rw [actual_connection lp zp]
  exact trace_coeff a
theorem trace_jet {L μ z:ℝ}(lp:0<L)(zp:0<z)(a:I):
    HasDerivAt (fun t=>traceConn L μ t a) (5/z^2*delta a 0) z:=by
  have A:=((hasDerivAt_const z (-5:ℝ)).fun_div (hasDerivAt_id' z) zp.ne').mul_const (delta a 0)
  have A':HasDerivAt (fun t:ℝ=> -5/t*delta a 0) (5/z^2*delta a 0) z:=by
    apply A.congr_deriv;ring
  apply A'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds zp] with t ht
  exact actual_trace lp ht a
theorem trace_partial {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:I):
    coordD (fun t=>traceConn L μ t a) z b=delta b 0*(5/z^2*delta a 0):=by
  by_cases hb:b=0 <;>simp [coordD,delta,hb,(trace_jet lp zp a).deriv]
def actualRicci (L μ z:ℝ)(a b:I):ℝ:=
  (∑k:I,coordD (fun t=>actualConnection L μ t k a b) z k)-
  coordD (fun t=>traceConn L μ t a) z b+
  ∑k:I,∑j:I,(actualConnection L μ z k k j*actualConnection L μ z j a b-
            actualConnection L μ z k b j*actualConnection L μ z j a k)
theorem actual_ricci {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:I):
    actualRicci L μ z a b= -4/L^2*metric L μ z a b:=by
  unfold actualRicci
  simp_rw [conn_partial lp zp,trace_partial lp zp,actual_connection lp zp]
  fin_cases a <;>fin_cases b <;>norm_num [Fin.sum_univ_succ,coeff,coeffD,eta,delta,metric] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
#print axioms actual_ricci
#print axioms trace_jet
end AdS5CFT4.Gauge.NullWave
