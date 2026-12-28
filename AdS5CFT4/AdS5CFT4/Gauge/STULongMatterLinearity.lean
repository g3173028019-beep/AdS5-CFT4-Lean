import AdS5CFT4.Gauge.STULongMetricLinearity
/-! Separate the matter accelerations from the metric Cramer
solve so the proof does not unfold the latter at every occurrence. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem b_acc_linear(M:Base)(P:RadialMatter)(L:ℝ)(s k aa bb:ℂ)(a b:State15)(d e:TripleC):
    bAccelPoint M P (stateFields s k (linState aa bb a b)) (linTriple aa bb d e) L=
      aa*bAccelPoint M P (stateFields s k a) d L+bb*bAccelPoint M P (stateFields s k b) e L:=by
  norm_num [bAccelPoint,bForcePoint,uForcePoint,axForcePoint,freqPoint,mom,stateFields,linState,linTriple,Fin.sum_univ_three] <;>ring
theorem x_acc_linear(M:Base)(P:RadialMatter)(L:ℝ)(s k aa bb:ℂ)(a b:State15)(d e:TripleC)(i:N):
    xAccelPoint M P (stateFields s k (linState aa bb a b)) (linTriple aa bb d e) L i=
      aa*xAccelPoint M P (stateFields s k a) d L i+bb*xAccelPoint M P (stateFields s k b) e L i:=by
  fin_cases i <;>norm_num [xAccelPoint,xForcePoint,projectC,uForcePoint,axForcePoint,freqPoint,mom,stateFields,linState,linTriple,Fin.sum_univ_three] <;>ring
theorem q_acc_linear(M:Base)(P:RadialMatter)(L:ℝ)(s k aa bb:ℂ)(a b:State15)(i:N):
    axAccelPoint M P (stateFields s k (linState aa bb a b)) L i=
      aa*axAccelPoint M P (stateFields s k a) L i+bb*axAccelPoint M P (stateFields s k b) L i:=by
  fin_cases i <;>norm_num [axAccelPoint,freqPoint,mom,stateFields,linState] <;>ring
#print axioms b_acc_linear
#print axioms x_acc_linear
#print axioms q_acc_linear
end AdS5CFT4.Gauge.STULongDual
