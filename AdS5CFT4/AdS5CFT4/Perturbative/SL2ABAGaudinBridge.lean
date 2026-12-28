import AdS5CFT4.Perturbative.SL2ABAPhysicalGram
import AdS5CFT4.Perturbative.QSCHahnGaudinNormalization
/-! # Actual two-site norm equals the independently derived Gaudin determinant expression.
The left-hand side is the original commuting monodromy creation
product in the independently measured singleton tensor Gram.
The right-hand side is the actual root-coordinate Hessian determinant
and explicit bare rapidity factors. Both are derived separately at every
finite spin (physical cyclic trace for even S). -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open AdS5CFT4.SUSY.Singleton AdS5CFT4.Perturbative.QSC.Hahn

theorem actual_aba_gaudin_norm(s t:Finset (Fin 4))(S:ℕ):
    (doubleGram (measuredState s t S) (measuredState s t S)).re=
      (gaudinMatrix (rootOrder S)).det*actualNormFactor S:=by
  rw [aba_norm_closed,normalized_gaudin_closed]
end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.actual_aba_gaudin_norm
