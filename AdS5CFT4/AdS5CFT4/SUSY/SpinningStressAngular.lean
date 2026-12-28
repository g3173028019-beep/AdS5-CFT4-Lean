import AdS5CFT4.SUSY.SpinningStressStructures
/-! Actual S³ projections of the rank-two stress insertions. All powers
and signs stay in the original cyclic V conventions. The six coefficients
come from the real sphere moments; unequal external spins integrate to zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex MeasureTheory

lemma actual_pair_integral_same(j p:ℕ)(z w:Four)(hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,pairTerm j p p z w s ∂angular)=
      2*(Real.pi:ℂ)^2*(dot z w)^(j+p)*angularCoefficient p:=by
  unfold pairTerm
  rw [term_integral_equal (j+p) j (by omega) z w hz hw,Nat.add_sub_cancel_left]

lemma actual_pair_integral_diff(j p q:ℕ)(N:p≠q)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,pairTerm j p q z w s ∂angular)=0:=by
  unfold pairTerm
  exact term_integral_unequal (j+p) (j+q) j (by omega) (by omega) z w hz hw

lemma actual_raw_integral(t:StressPattern)(j p q:ℕ)(z w:Four)(hz:dot z z=0)(hw:dot w w=0):
    (∫s:S,stressRadialTerm t j p q z w s ∂angular)=
      leadingWeight t*(∫s:S,pairTerm j (p+leftDegree t) (q+rightDegree t) z w s ∂angular)+
      traceWeight t*(∫s:S,pairTerm (j+1) p q z w s ∂angular):=by
  simp_rw [actual_stress_radial t j p q z w hz hw]
  rw [integral_add,integral_const_mul,integral_const_mul]
  · exact (continuous_const.mul (pair_term_cont _ _ _ z w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (pair_term_cont _ _ _ z w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def leftSpin(t:StressPattern)(j p:ℕ):ℕ:=j+p+leftDegree t
def rightSpin(t:StressPattern)(j q:ℕ):ℕ:=j+q+rightDegree t

def stressCoefficient(t:StressPattern)(p:ℕ):ℂ:=
  leadingWeight t*angularCoefficient (p+leftDegree t)+traceWeight t*angularCoefficient p

theorem actual_same_spin(t:StressPattern)(j p q:ℕ)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0)(E:leftSpin t j p=rightSpin t j q):
    (∫s:S,stressRadialTerm t j p q z w s ∂angular)=
      2*(Real.pi:ℂ)^2*(dot z w)^(leftSpin t j p)*stressCoefficient t p:=by
  have F:p+leftDegree t=q+rightDegree t:=by unfold leftSpin rightSpin at E;omega
  rw [actual_raw_integral t j p q z w hz hw,←F,actual_pair_integral_same j _ z w hz hw]
  have G:j+(p+leftDegree t)=leftSpin t j p:=by unfold leftSpin;omega
  rw [G]
  unfold stressCoefficient
  cases t <;> simp only [leadingWeight,traceWeight,leftDegree,rightDegree,Nat.add_zero,zero_mul,add_zero]
  all_goals try ring
  · have H:p=q:=by simp only [leftDegree,rightDegree] at F;omega
    rw [←H,actual_pair_integral_same (1+j) p z w hz hw]
    have I:1+j+p=leftSpin .lr j p:=by change 1+j+p=j+p+1;omega
    rw [I]
    ring

theorem actual_different_spin(t:StressPattern)(j p q:ℕ)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0)(N:leftSpin t j p≠rightSpin t j q):
    (∫s:S,stressRadialTerm t j p q z w s ∂angular)=0:=by
  have F:p+leftDegree t≠q+rightDegree t:=by unfold leftSpin rightSpin at N;omega
  rw [actual_raw_integral t j p q z w hz hw,actual_pair_integral_diff j _ _ F z w hz hw,mul_zero,zero_add]
  cases t <;> simp only [traceWeight,zero_mul]
  · have H:p≠q:=by simp only [leftDegree,rightDegree] at F;omega
    rw [actual_pair_integral_diff (j+1) p q H z w hz hw,mul_zero]

#print axioms actual_raw_integral
#print axioms actual_same_spin
#print axioms actual_different_spin
end AdS5CFT4.SUSY.SpinningMarginal
