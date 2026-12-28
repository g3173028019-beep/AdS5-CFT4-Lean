import AdS5CFT4.SUSY.StressDilatinoColorRead
import AdS5CFT4.SUSY.StressDilatinoNormalized
import AdS5CFT4.SUSY.StressDilatinoWeights
/-! One and the same norm-one state carries the actual Δ=7/2,
chiral spin-1/2 and fundamental highest weight and evaluates to
the original gauge trace. This fixes the relative component
normalization in the selected oscillator convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct

theorem normalized_dilatino_quantum_numbers:
    (doubleGram normalizedDilatino normalizedDilatino).re=1 ∧
    doubleOp energy normalizedDilatino=(7/2:ℂ) • normalizedDilatino ∧
    (∀a:Bool,doubleOp (spinCartan a) normalizedDilatino=(if a then (1/2:ℂ) else 0) • normalizedDilatino) ∧
    (∀a:Fin 4,doubleOp (R a a) normalizedDilatino=dilRweight a • normalizedDilatino) ∧
    (∀a b:Fin 2,doubleOp (K a b) normalizedDilatino=0) ∧
    (∀a b:Fin 4,a<b→doubleOp (R a b) normalizedDilatino=0) ∧
    (∀a:Bool,doubleOp (spinRaise a) normalizedDilatino=0):=by
  refine ⟨normalized_dilatino_norm,?_,?_,?_,?_,?_,?_⟩
  · rw [normalizedDilatino,map_smul,actual_dilatino_energy,smul_comm]
  · intro a;rw [normalizedDilatino,map_smul,actual_dilatino_spin,smul_comm]
  · intro a;rw [normalizedDilatino,map_smul,actual_dilatino_Rweight,smul_comm]
  · intro a b;rw [normalizedDilatino,map_smul,actual_dilatino_K,smul_zero]
  · intro a b h;rw [normalizedDilatino,map_smul,actual_dilatino_Rhighest a b h,smul_zero]
  · intro a;rw [normalizedDilatino,map_smul,actual_dilatino_Lorentz_highest,smul_zero]

theorem normalized_dilatino_F_lambda{A:Type*}[Ring A][Algebra ℂ A]{N:ℕ}
    (X:Fin 2→MatA N ℂ)(ferm:Fin 2→MatA N A):
    dilPhysicalRead X ferm normalizedDilatino=((2:ℂ)*dilPhase*dilScale) •
      ((scalarEmbed (X 1)*ferm 0).trace-(scalarEmbed (X 0)*ferm 1).trace):=by
  rw [normalizedDilatino,map_smul,actual_dilatino_F_lambda,smul_smul,mul_comm dilScale]

#print axioms normalized_dilatino_quantum_numbers
#print axioms normalized_dilatino_F_lambda
end AdS5CFT4.SUSY.Singleton.Stress
