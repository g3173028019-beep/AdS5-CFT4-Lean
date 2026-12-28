import AdS5CFT4.Moduli.TenS5ChiralE6CubicSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped Matrix BigOperators
lemma cert_crossZ_comm(g:Pair15):∀h:Pair15,crossZ g h=crossZ h g:=by fin_cases g <;>decide
lemma actual_epsGauge_swap12(g h k:Pair15):epsGaugeZ g h k=epsGaugeZ h g k:=by unfold epsGaugeZ;rw [cert_crossZ_comm g h];ring
lemma actual_epsGauge_swap23(g h k:Pair15):epsGaugeZ g h k=epsGaugeZ g k h:=by unfold epsGaugeZ;rw [cert_crossZ_comm h k];ring
lemma actual_dMixed_swap(g:Pair15)(u v:Axis×Fin 2):dMixedZ g u v=dMixedZ g v u:=by unfold dMixedZ epsDoubleZ;ring
lemma actual_dSymbol_swap12(i j k:Idx):dSymbolZ i j k=dSymbolZ j i k:=by
 cases i <;>cases j <;>cases k <;>first | rfl | apply actual_epsGauge_swap12 | apply actual_dMixed_swap
lemma actual_dSymbol_swap23(i j k:Idx):dSymbolZ i j k=dSymbolZ i k j:=by
 cases i <;>cases j <;>cases k <;>first | rfl | apply actual_epsGauge_swap23 | apply actual_dMixed_swap
def cubicRank:Idx→ℕ|.inl g=>g.val|.inr k=>15+2*k.1.val+k.2.val
def sortedCubicOK(i j k:Idx):Prop:=cubicRank i≤cubicRank j→cubicRank j≤cubicRank k→cubicOK i j k
instance sortedCubicDecidable(i j k:Idx):Decidable (sortedCubicOK i j k):=by unfold sortedCubicOK;infer_instance
def gaugeGroup(q:Fin 3)(r:Fin 5):Pair15:=⟨5*q.val+r.val,by omega⟩
#print axioms actual_dSymbol_swap12
#print axioms actual_dSymbol_swap23
end AdS5CFT4.Moduli.ChiralE6
