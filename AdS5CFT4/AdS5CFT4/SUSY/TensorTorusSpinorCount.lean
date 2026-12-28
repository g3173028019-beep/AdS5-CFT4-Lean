import AdS5CFT4.SUSY.TensorTorusSpinorReality
import AdS5CFT4.SUSY.D5WilsonRealityCount
/-! The actual SMW fixed space, not a mere count of spinor
labels. The generic real-linear graph equivalence is reused
from D5WilsonRealityCount; here its reality map is explicit
and has been independently checked against the real chiral
spinor conjugation. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.TensorSpin

def smw:Submodule ℝ (Half×Half):=D5Wilson.paired (-quaterLinear)
theorem actual_smw_fixed(p:Half×Half):p∈smw↔realPair p=p:=by
 rw [actual_fixed_iff]
 rfl
def smwEquiv:Half≃ₗ[ℝ]smw:=D5Wilson.pairedEquiv (-quaterLinear)
theorem actual_smw_dimension:Module.finrank ℝ smw=16:=by
 rw [←LinearEquiv.finrank_eq smwEquiv]
 exact D5Wilson.halfModes_real_dim
theorem pack_injective:Function.Injective pack:=by
 intro p q H
 apply Prod.ext
 · funext ai
   rcases ai with ⟨a,i⟩
   fin_cases a
   · exact congrArg (fun M:M4=>M 0 i) H
   · exact congrArg (fun M:M4=>M 1 i) H
 · funext ai
   rcases ai with ⟨a,i⟩
   fin_cases a
   · exact congrArg (fun M:M4=>M 2 i) H
   · exact congrArg (fun M:M4=>M 3 i) H
theorem actual_smw_matrix(p:Half×Half):
 p∈smw↔J*conjMat (pack p)*Jᵀ=pack p:=by
 rw [actual_smw_fixed,←actual_spinor_reality]
 exact ⟨congrArg pack,fun H=>pack_injective H⟩
#print axioms actual_smw_dimension
#print axioms actual_smw_matrix
end AdS5CFT4.SUSY.TensorSpin
