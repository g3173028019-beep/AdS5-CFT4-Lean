import AdS5CFT4.Protected.FiniteColorFixedScalarSpectrum
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label Mix H scalarPairDensity gram gram_positive gram_nonneg gram_sum_left gram_sum_right gram_smul_left gram_smul_right)
open scoped Classical BigOperators ComplexConjugate
variable {K N m:ℕ} {a:Fin (m+2)→Label K 0}
abbrev ScalarSpecIndex(N:ℕ)(a:Fin (m+2)→Label K 0):=Fin (Module.finrank ℂ (ScalarPhysicalSpan N a))
abbrev ScalarSpecBasis(N:ℕ)(a:Fin (m+2)→Label K 0):=Module.Basis (ScalarSpecIndex N a) ℂ (ScalarPhysicalSpan N a)
def scalarBasisPacket(B:ScalarSpecBasis N a)(c:ScalarSpecIndex N a→ℂ):Mix K 0 N:=∑i,c i • (B i).val
lemma actual_scalar_basis_overlap(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(c:ScalarSpecIndex N a→ℂ)(i:ScalarSpecIndex N a):
 gram (B i).val (scalarBasisPacket B c)=c i:=by
 unfold scalarBasisPacket
 simp_rw [gram_sum_right,gram_smul_right,O]
 rw [sum_eq_single i]
 · simp
 · intro j _ h;simp [Ne.symm h]
 · simp
theorem actual_scalar_basis_norm(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(c:ScalarSpecIndex N a→ℂ):
 gram (scalarBasisPacket B c) (scalarBasisPacket B c)=((∑i:ScalarSpecIndex N a,‖c i‖^2:ℝ):ℂ):=by
 conv_lhs=>arg 1;rw [scalarBasisPacket]
 simp_rw [gram_sum_left,gram_smul_left,actual_scalar_basis_overlap B O]
 rw [Complex.ofReal_sum]
 apply sum_congr rfl;intro i _
 rw [Complex.star_def,mul_comm,Complex.mul_conj',Complex.ofReal_pow]
lemma actual_scalar_basis_reconstruct(B:ScalarSpecBasis N a)(x:ScalarPhysicalSpan N a):scalarBasisPacket B (fun i=>B.repr x i)=x.val:=by
 have E:=congrArg (fun z:ScalarPhysicalSpan N a=>(ScalarPhysicalSpan N a).subtype z) (B.sum_repr x)
 simp only [map_sum,map_smul] at E
 change (∑i:ScalarSpecIndex N a,B.repr x i • (B i).val)=x.val at E
 exact E
def scalarSourceOverlap(B:ScalarSpecBasis N a)(x:ScalarPhysicalSpan N a)(i:ScalarSpecIndex N a):ℂ:=gram (B i).val x.val
lemma scalar_source_overlap_repr(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(x:ScalarPhysicalSpan N a)(i:ScalarSpecIndex N a):scalarSourceOverlap B x i=B.repr x i:=by
 unfold scalarSourceOverlap
 rw [←actual_scalar_basis_reconstruct B x,actual_scalar_basis_overlap B O]
theorem actual_scalar_source_norm(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(x:ScalarPhysicalSpan N a):
 (gram x.val x.val).re=∑i:ScalarSpecIndex N a,‖scalarSourceOverlap B x i‖^2:=by
 simp_rw [scalar_source_overlap_repr B O x]
 rw [←actual_scalar_basis_reconstruct B x,actual_scalar_basis_norm B O,Complex.ofReal_re]
lemma actual_scalar_residual_reconstruct(B:ScalarSpecBasis N a)(e:ScalarSpecIndex N a→ℝ)(E:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)(x:ScalarPhysicalSpan N a)(μ:ℝ):
 H (scalarPairDensity K) x.val-(μ:ℂ)•x.val=scalarBasisPacket B (fun i=>(((e i-μ:ℝ):ℂ)*B.repr x i)):=by
 rw [←actual_scalar_basis_reconstruct B x]
 unfold scalarBasisPacket
 simp_rw [map_sum,map_smul,E,smul_sum]
 rw [←sum_sub_distrib];apply sum_congr rfl;intro i _
 rw [smul_smul,smul_smul,←sub_smul]
 congr 1;push_cast;ring
theorem actual_scalar_source_residual_norm(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(e:ScalarSpecIndex N a→ℝ)(E:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)(x:ScalarPhysicalSpan N a)(μ:ℝ):
 (gram (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val) (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val)).re=∑i:ScalarSpecIndex N a,(e i-μ)^2*‖scalarSourceOverlap B x i‖^2:=by
 rw [actual_scalar_residual_reconstruct B e E x μ,actual_scalar_basis_norm B O,Complex.ofReal_re]
 simp_rw [scalar_source_overlap_repr B O x,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
def scalarSourceWeight(B:ScalarSpecBasis N a)(x:ScalarPhysicalSpan N a)(i:ScalarSpecIndex N a):ℝ:=‖scalarSourceOverlap B x i‖^2/(gram x.val x.val).re
lemma actual_scalar_source_weight_nonnegative(B:ScalarSpecBasis N a)(x:ScalarPhysicalSpan N a)(i:ScalarSpecIndex N a):0≤scalarSourceWeight B x i:=div_nonneg (sq_nonneg _) (gram_nonneg _)
theorem actual_scalar_source_weight_normalized(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(x:ScalarPhysicalSpan N a)(X:x≠0):
 (∑i:ScalarSpecIndex N a,scalarSourceWeight B x i)=1:=by
 have V:x.val≠0:=fun Z=>X (Subtype.ext Z)
 have P:=gram_positive x.val V
 unfold scalarSourceWeight
 rw [←sum_div,←actual_scalar_source_norm B O x,div_self P.ne']
theorem actual_scalar_source_gaussian_weight(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(x:ScalarPhysicalSpan N a)(v:P (m+2)→ℂ)(X:x.val=scalarFockPacket N a v)(i:ScalarSpecIndex N a):
 ∃w:P (m+2)→ℂ,scalarFockPacket N a w=(B i).val∧Gaussian.inner (literalPacket N a w) (literalPacket N a w)=1∧scalarSourceWeight B x i=‖Gaussian.inner (literalPacket N a w) (literalPacket N a v)‖^2/(Gaussian.inner (literalPacket N a v) (literalPacket N a v)).re:=by
 obtain ⟨w,E⟩:=(B i).property
 change scalarFockPacket N a w=(B i).val at E
 refine ⟨w,E,?_,?_⟩
 · rw [←actual_scalar_fock_packet,E,O];simp
 · unfold scalarSourceWeight scalarSourceOverlap
   rw [←E,X,actual_scalar_fock_packet,actual_scalar_fock_packet]
#print axioms actual_scalar_source_norm
#print axioms actual_scalar_source_residual_norm
#print axioms actual_scalar_source_weight_normalized
#print axioms actual_scalar_source_gaussian_weight
end AdS5CFT4.Protected.MultiFlavorJM
