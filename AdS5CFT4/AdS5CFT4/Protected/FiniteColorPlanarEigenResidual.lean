import AdS5CFT4.Protected.FiniteColorCanonicalPlanarMatrix
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Matrix
open AdS5CFT4.SUSY.FullMixed (PN Label Mix H scalarPairDensity scalarCoeffAct scalarCoeffCap actual_scalar_coeffAct_bound actual_scalar_packet_H)
open scoped Classical BigOperators
variable {K N m:ℕ}
lemma scalar_fock_add(a:Fin (m+2)→Label K 0)(v w:P (m+2)→ℂ):scalarFockPacket N a (v+w)=scalarFockPacket N a v+scalarFockPacket N a w:=by
 simp only [scalarFockPacket,Pi.add_apply,add_smul,sum_add_distrib]
lemma scalar_fock_sub(a:Fin (m+2)→Label K 0)(v w:P (m+2)→ℂ):scalarFockPacket N a (v-w)=scalarFockPacket N a v-scalarFockPacket N a w:=by
 simp only [scalarFockPacket,Pi.sub_apply,sub_smul,sum_sub_distrib]
lemma scalar_fock_smul(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(z:ℂ):scalarFockPacket N a (z•v)=z•scalarFockPacket N a v:=by
 simp only [scalarFockPacket,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]
theorem actual_canonical_eigen_residual_read(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(I:orbitInvariant a v)(e:ℝ)
 (E:H (scalarPairDensity K) (scalarFockPacket N a v)=(e:ℂ)•scalarFockPacket N a v):
 canonicalPlanarMatrix a*ᵥv-(e:ℂ)•v= -((N:ℂ)⁻¹•orbitAverage a (scalarCoeffAct false v)):=by
 let raw:=scalarCoeffAct true v+(N:ℂ)⁻¹•scalarCoeffAct false v-(e:ℂ)•v
 have Z:scalarFockPacket N a raw=0:=by
   unfold raw
   rw [scalar_fock_sub,scalar_fock_add,scalar_fock_smul,scalar_fock_smul,←actual_scalar_packet_H hN,E,sub_self]
 have A:orbitAverage a raw=0:=(actual_scalar_fock_kernel hN hr a raw).mp Z
 rw [←actual_orbit_matrix_read] at A
 unfold raw at A
 rw [Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul] at A
 simp_rw [actual_orbit_matrix_read,actual_average_fixed a v I] at A
 have P:canonicalPlanarMatrix a*ᵥv=orbitAverage a (scalarCoeffAct true v):=by rw [actual_canonical_matrix_read,actual_average_fixed a v I]
 rw [←P] at A
 apply eq_neg_of_add_eq_zero_left
 calc _=canonicalPlanarMatrix a*ᵥv+(N:ℂ)⁻¹•orbitAverage a (scalarCoeffAct false v)-(e:ℂ)•v:=by abel
      _=0:=A
theorem actual_canonical_eigen_residual_bound(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(I:orbitInvariant a v)(e:ℝ)
 (E:H (scalarPairDensity K) (scalarFockPacket N a v)=(e:ℂ)•scalarFockPacket N a v):
 eNormSq (canonicalPlanarMatrix a*ᵥv-(e:ℂ)•v)≤(scalarCoeffCap m/(N:ℝ))^2*eNormSq v:=by
 rw [actual_canonical_eigen_residual_read hN hr a v I e E]
 have F:eNormSq (-((N:ℂ)⁻¹•orbitAverage a (scalarCoeffAct false v)))=((N:ℝ)⁻¹)^2*eNormSq (orbitAverage a (scalarCoeffAct false v)):=by
   unfold eNormSq
   simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,norm_neg,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow]
   rw [←mul_sum]
 rw [F]
 calc _≤((N:ℝ)⁻¹)^2*(scalarCoeffCap m^2*eNormSq v):=mul_le_mul_of_nonneg_left ((actual_orbit_average_contraction a (scalarCoeffAct false v)).trans (actual_scalar_coeffAct_bound false v)) (sq_nonneg _)
      _=_:=by ring
theorem actual_physical_eigen_canonical(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(e:ℝ)
 (V:scalarFockPacket N a v≠0)(E:H (scalarPairDensity K) (scalarFockPacket N a v)=(e:ℂ)•scalarFockPacket N a v):
 ∃w:P (m+2)→ℂ,w≠0∧orbitInvariant a w∧scalarFockPacket N a w=scalarFockPacket N a v∧eNormSq (canonicalPlanarMatrix a*ᵥw-(e:ℂ)•w)≤(scalarCoeffCap m/(N:ℝ))^2*eNormSq w:=by
 refine ⟨orbitAverage a v,?_,actual_average_invariant a v,actual_scalar_fock_average N a v,?_⟩
 · intro Z;apply V;rw [←actual_scalar_fock_average N a v,Z];simp [scalarFockPacket]
 · apply actual_canonical_eigen_residual_bound hN hr a _ (actual_average_invariant a v) e
   rw [actual_scalar_fock_average];exact E
#print axioms actual_canonical_eigen_residual_read
#print axioms actual_canonical_eigen_residual_bound
#print axioms actual_physical_eigen_canonical
end AdS5CFT4.Protected.MultiFlavorJM
