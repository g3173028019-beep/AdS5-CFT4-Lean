import AdS5CFT4.Moduli.TenS5ChiralE6CubicOrder
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped Matrix BigOperators
set_option maxHeartbeats 800000
lemma cert_sorted_tensor(i:Axis)(a:Fin 2):∀j k:Idx,sortedCubicOK (.inr (i,a)) j k:=by fin_cases i <;>fin_cases a <;>decide
#print axioms cert_sorted_tensor
end AdS5CFT4.Moduli.ChiralE6
