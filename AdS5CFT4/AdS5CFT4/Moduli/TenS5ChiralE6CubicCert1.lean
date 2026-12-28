import AdS5CFT4.Moduli.TenS5ChiralE6CubicOrder
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped Matrix BigOperators
set_option maxHeartbeats 800000
lemma cert_sorted_g1(r:Fin 5):∀j k:Idx,sortedCubicOK (.inl (gaugeGroup 1 r)) j k:=by fin_cases r <;>decide
#print axioms cert_sorted_g1
end AdS5CFT4.Moduli.ChiralE6
