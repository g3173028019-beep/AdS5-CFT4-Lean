import AdS5CFT4.Moduli.TenS5SL3SectorSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open ChiralTTGeometry ChiralE6
lemma cert_sectorD_high(a t:Tri):∀n m:BIdx,signedD (.inr (highAxis a,t)) n m=sectorD (.inr (highAxis a,t)) n m:=by fin_cases a <;>fin_cases t <;>decide
#print axioms cert_sectorD_high
end AdS5CFT4.Moduli.ChiralSL3
