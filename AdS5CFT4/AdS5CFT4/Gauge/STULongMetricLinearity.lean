import AdS5CFT4.Gauge.STULongState
/-! Exact complex linearity of the physically constrained
metric derivative as a function of fifteen initial numbers.
This is derived from the full source and Cramer equations, not
a declaration that the numerical evolution is linear. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def linState(aa bb:ℂ)(a b:State15):State15:=fun i=>aa*a i+bb*b i
def linTriple(aa bb:ℂ)(a b:TripleC):TripleC:=⟨aa*a.u+bb*b.u,aa*a.v+bb*b.v,aa*a.w+bb*b.w⟩
theorem rhs_con_linear(M:Base)(B:BgJet)(P:RadialMatter)(s k aa bb:ℂ)(a b:State15):
    rhsCon M B P (stateFields s k (linState aa bb a b))=
      linTriple aa bb (rhsCon M B P (stateFields s k a)) (rhsCon M B P (stateFields s k b)):=by
  apply triple_ext
  · simp only [rhsCon,linTriple,mom,matRt,j1,fGrad,stateFields,linState,Fin.sum_univ_three,Complex.real_smul]
    norm_num <;>ring
  · simp only [rhsCon,linTriple,mom,matRz,j1,fGrad,stateFields,linState,Fin.sum_univ_three,Complex.real_smul]
    norm_num <;>ring
  · simp only [rhsCon,linTriple,mom,matH,matQ,matU,j1,fGrad,stateFields,linState,Fin.sum_univ_three,Complex.real_smul]
    norm_num <;>ring
theorem solve_con_linear(M:Base)(B:BgJet)(s p aa bb:ℂ)(a b:TripleC):
    solveCon M B s p (linTriple aa bb a b)=linTriple aa bb (solveCon M B s p a) (solveCon M B s p b):=by
  apply triple_ext <;>simp only [solveCon,linTriple] <;>ring
def metricAtState(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(a:State15):TripleC:=
  solveCon M B s (Complex.I*k) (rhsCon M B P (stateFields s k a))
theorem metric_at_state_linear(M:Base)(B:BgJet)(P:RadialMatter)(s k aa bb:ℂ)(a b:State15):
    metricAtState M B P s k (linState aa bb a b)=
      linTriple aa bb (metricAtState M B P s k a) (metricAtState M B P s k b):=by
  unfold metricAtState;rw [rhs_con_linear,solve_con_linear]
#print axioms metric_at_state_linear
end AdS5CFT4.Gauge.STULongDual
