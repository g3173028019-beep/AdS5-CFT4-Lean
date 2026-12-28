import AdS5CFT4.Moduli.TenS5SL3SectorSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open ChiralTTGeometry ChiralE6
lemma cert_sectorD_mixed(a b:Tri):∀n m:BIdx,signedD (.inl (a,b)) n m=sectorD (.inl (a,b)) n m:=by fin_cases a <;>fin_cases b <;>decide
#print axioms cert_sectorD_mixed
end AdS5CFT4.Moduli.ChiralSL3
