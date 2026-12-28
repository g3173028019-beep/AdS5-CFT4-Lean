import AdS5CFT4.SUSY.HarmonicExteriorNormTransport
/-! Genuine measured pair norm: normalized fermionic occupancy
contributes one and the Bargmann bosonic occupation contributes
its actual factorial product. The independent site factors
therefore multiply in the real measured free Gram. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset MvPolynomial
open scoped Classical TensorProduct BigOperators
lemma mapped_weight (q:Bool×Fin 4):
    DerivativeFermion.weight (mappedIndex q)=DerivativeFermion.mjWeight (fIndex q) := by
  simp [mappedIndex,DerivativeFermion.weight,DerivativeFermion.mjWeight]

lemma weighted_fs_unit (p:FullMixed.Odd 8 1):
    star (fs p)*(fs p*(DerivativeFermion.mjWeight p:ℂ))=1 := by
  calc
    _= (star (fs p)*(DerivativeFermion.mjWeight p:ℂ))*fs p := by ring
    _=1 := by rw [fs_weight,inv_mul_cancel₀ (fs_nonzero p)]

theorem exterior_norm_one (s:Finset (Bool×Fin 4)):
    DerivativeFermion.gram (fEq (exteriorBasis s)) (fEq (exteriorBasis s))=1 := by
  obtain ⟨e,he,E⟩:=mapped_exterior_basis s
  rw [E,DerivativeFermion.gram_smul_left,DerivativeFermion.gram_smul_right,
      DerivativeFermion.gram_basis,if_pos rfl]
  have P:(DerivativeFermion.packetWeight (s.map mappedIndex.toEmbedding):ℂ)=
      ∏q∈s,(DerivativeFermion.mjWeight (fIndex q):ℂ):=by
    rw [DerivativeFermion.packetWeight,Finset.prod_map]
    push_cast
    simp [mapped_weight]
  have Q:star e*e=1:=by rcases he with rfl|rfl <;> norm_num
  rw [P]
  change (starRingEnd ℂ) (e * (∏q∈s,fs (fIndex q))) * (e * (∏q∈s,fs (fIndex q)) *
    ∏q∈s,(DerivativeFermion.mjWeight (fIndex q):ℂ))=1
  rw [map_mul,map_prod]
  simp only [starRingEnd_apply]
  calc
    _=(star e*e) *((∏q∈s,star (fs (fIndex q)))*(∏q∈s,fs (fIndex q))*
      (∏q∈s,(DerivativeFermion.mjWeight (fIndex q):ℂ))) := by ring
    _=1 := by
      rw [Q,one_mul,←prod_mul_distrib,←prod_mul_distrib]
      apply prod_eq_one
      intro q _
      rw [mul_assoc,weighted_fs_unit]

theorem norm_weight_bos (o:Occ):normWeight o=∏q:Bool×BI,((o.1 q).factorial:ℝ) := by
  have B:basis o=monomial o.1 1⊗ₜ[ℂ]exteriorBasis o.2:=by rcases o with ⟨m,s⟩;simp [basis]
  rw [normWeight,B,gram,pairEq_on_monomial,FullMixed.gram_single,if_pos rfl,
    exterior_norm_one,mul_one,Complex.ofReal_re]
  unfold FullMixed.bw
  rw [←Equiv.prod_comp bIndex]
  simp [occEq_apply]

def siteNorm (u:SiteOcc):ℝ:=∏q:BI,(u.1 q).factorial
lemma site_norm_pos (u:SiteOcc):0<siteNorm u:=Finset.prod_pos (fun q _=>by positivity)

theorem norm_weight_factor (u v:SiteOcc):normWeight (pairRead u v)=siteNorm u*siteNorm v := by
  rw [norm_weight_bos,Fintype.prod_prod_type]
  simp [pairRead_bos,siteNorm,mul_comm]

#print axioms exterior_norm_one
#print axioms norm_weight_bos
#print axioms norm_weight_factor
end AdS5CFT4.SUSY.HarmonicPair
