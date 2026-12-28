import AdS5CFT4.Protected.FiniteColorBPSBlockNorm
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (gram)
open scoped Classical BigOperators
variable {p q N:ℕ}
def bpsOPEAmplitude(B:ScalarSpecBasis N (bpsBlockLabel p q))(s:P (p+1))(t:P (q+1))(i:ScalarSpecIndex N (bpsBlockLabel p q)):ℂ:=
 scalarSourceOverlap B (bpsFixedSource N s t) i / (Real.sqrt (bpsExternalNorm N s*bpsExternalNorm N t):ℂ)
theorem actual_bps_OPE_weight(hN:0<N)(B:ScalarSpecBasis N (bpsBlockLabel p q))(s:P (p+1))(t:P (q+1))(i:ScalarSpecIndex N (bpsBlockLabel p q)):
 ‖bpsOPEAmplitude B s t i‖^2=scalarSourceWeight B (bpsFixedSource N s t) i:=by
 have D:0≤bpsExternalNorm N s*bpsExternalNorm N t:=mul_nonneg (bps_external_norm_pos hN s).le (bps_external_norm_pos hN t).le
 unfold bpsOPEAmplitude scalarSourceWeight
 rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt D,actual_bps_fixed_source_norm]
theorem actual_bps_OPE_normalized(hN:0<N)(B:ScalarSpecBasis N (bpsBlockLabel p q))(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(s:P (p+1))(t:P (q+1)):
 (∑i:ScalarSpecIndex N (bpsBlockLabel p q),‖bpsOPEAmplitude B s t i‖^2)=1:=by
 simp_rw [actual_bps_OPE_weight hN]
 exact actual_scalar_source_weight_normalized B O _ (actual_bps_fixed_source_nonzero hN s t)
theorem actual_bps_OPE_literal(B:ScalarSpecBasis N (bpsBlockLabel p q))(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(s:P (p+1))(t:P (q+1))(i:ScalarSpecIndex N (bpsBlockLabel p q)):
 ∃w:P (p+q+2)→ℂ,scalarFockPacket N (bpsBlockLabel p q) w=(B i).val∧
 Gaussian.inner (literalPacket N (bpsBlockLabel p q) w) (literalPacket N (bpsBlockLabel p q) w)=1∧
 bpsOPEAmplitude B s t i=Gaussian.inner (literalPacket N (bpsBlockLabel p q) w) (bpsTag N (Sum.inl 0) (bpsColorTrace N s)*bpsTag N (Sum.inl 1) (bpsColorTrace N t))/(Real.sqrt (bpsExternalNorm N s*bpsExternalNorm N t):ℂ):=by
 obtain ⟨w,J⟩:=(B i).property
 change scalarFockPacket N (bpsBlockLabel p q) w=(B i).val at J
 refine ⟨w,J,?_,?_⟩
 · rw [←actual_scalar_fock_packet,J,O];simp
 · unfold bpsOPEAmplitude scalarSourceOverlap
   change gram (B i).val (scalarFockPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t))/(Real.sqrt (bpsExternalNorm N s*bpsExternalNorm N t):ℂ)=_
   rw [←J,actual_scalar_fock_packet,actual_bps_block_packet]
#print axioms actual_bps_OPE_weight
#print axioms actual_bps_OPE_normalized
#print axioms actual_bps_OPE_literal
end AdS5CFT4.Protected.MultiFlavorJM
