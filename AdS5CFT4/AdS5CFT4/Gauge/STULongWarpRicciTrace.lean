import AdS5CFT4.Gauge.STULongWarpRicciParts
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
theorem gamma_trace(B:ℝ)(b:V)(l:X):∑i:X,gamma B b i i l= -4*grad b l:=by
  fin_cases l <;>norm_num [gamma,grad,δ,η,Fin.sum_univ_succ] <;>ring
theorem trace_read(B:ℝ)(b:V)(j k:X):traceProduct B b j k=∑l:X,(-4*grad b l)*gamma B b l j k:=by
  unfold traceProduct
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [←Finset.sum_mul,gamma_trace]
theorem actual_traceProduct(B:ℝ)(b:V)(j k:X):
    traceProduct B b j k=traceExpected B b j k:=by
  rw [trace_read]
  fin_cases j <;>fin_cases k <;>
    norm_num [traceExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring

#print axioms actual_traceProduct
end AdS5CFT4.Gauge.STULong
