import AdS5CFT4.SUSY.SpinningStressWard
/-! Selected genuine vector external pair (each spin one), with all five
parity-even tensor structures before permutation/conservation reduction.
This is the actual charge constraint among T J J structures; no assumption
that a parity-even separated current three-point function has one structure. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex

def vectorStress:Fin 5→StressMonomial:=
  ![⟨.vv,0,1,1⟩,⟨.vv,1,0,0⟩,⟨.vl,0,0,1⟩,⟨.vr,0,1,0⟩,⟨.lr,0,0,0⟩]

lemma vectorSpinLeft(i:Fin 5):(vectorStress i).leftSpin=1:=by fin_cases i <;> rfl
lemma vectorSpinRight(i:Fin 5):(vectorStress i).rightSpin=1:=by fin_cases i <;> rfl

theorem actual_vector_coefficient(c:Fin 5→ℂ):
    (∑i,c i*(vectorStress i).coefficient)=
      -(3/16)*c 0+(3/4)*c 1+(3/16)*(c 2+c 3)-(3/8)*c 4:=by
  norm_num [Fin.sum_univ_succ,vectorStress,StressMonomial.coefficient,stressCoefficient,
    leadingWeight,traceWeight,leftDegree,angularCoefficient]
  ring

theorem normalized_vector_charge(c:Fin 5→ℂ)(delta:ℝ)
    (W:stressCharge vectorStress c bra ket=delta):
    -(3/16)*c 0+(3/4)*c 1+(3/16)*(c 2+c 3)-(3/8)*c 4=
      -(delta:ℂ)/(2*(Real.pi:ℂ)^2):=by
  rw [←actual_vector_coefficient]
  exact normalized_charge_ward vectorStress c 1 vectorSpinLeft vectorSpinRight delta W

theorem conserved_vector_charge(c:Fin 5→ℂ)
    (W:stressCharge vectorStress c bra ket=3):
    -(3/16)*c 0+(3/4)*c 1+(3/16)*(c 2+c 3)-(3/8)*c 4=
      -3/(2*(Real.pi:ℂ)^2):=by
  exact_mod_cast normalized_vector_charge c 3 (by exact_mod_cast W)

#print axioms actual_vector_coefficient
#print axioms normalized_vector_charge
#print axioms conserved_vector_charge
end AdS5CFT4.SUSY.SpinningMarginal
