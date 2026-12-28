import AdS5CFT4.Perturbative.FermionHexagonPartitionTwo

/-! Exact complex phase cancellation for the six physical source
assignments. Conjugation swaps reflected singleton momentum subsets,
and the completely full/empty terms acquire the same pair phase.
The source B²/(S_u S_v) consequently equals its norm square. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionPartition
open Complex
open scoped ComplexConjugate

theorem full_conj(h:Fin 2→Fin 2→ℂ)
    (H00:conj (h 0 0)= -h 1 1)(H01:conj (h 0 1)= -h 1 0)
    (H10:conj (h 1 0)= -h 0 1)(H11:conj (h 1 1)= -h 0 0):
    conj (full h)=full h:=by
  unfold full
  simp only [map_mul,H00,H01,H10,H11]
  ring

theorem six_term_phase(a b:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ)
    (A0:conj (a 0)=a 1)(A1:conj (a 1)=a 0)(B0:conj (b 0)=b 1)(B1:conj (b 1)=b 0)
    (SU:conj (S 0 1)=(S 0 1)⁻¹)(SV:conj (T 0 1)=(T 0 1)⁻¹)
    (SN:S 0 1≠0)(TN:T 0 1≠0)
    (UN:u 1 0≠0)(VN:v 1 0≠0)
    (U:conj (u 1 0)= -(S 0 1)*u 1 0)(V:conj (v 1 0)= -(T 0 1)*v 1 0)
    (H00:conj (h 0 0)= -h 1 1)(H01:conj (h 0 1)= -h 1 0)
    (H10:conj (h 1 0)= -h 0 1)(H11:conj (h 1 1)= -h 0 0)
    (K00:conj (k 0 0)= -k 1 1)(K01:conj (k 0 1)= -k 1 0)
    (K10:conj (k 1 0)= -k 0 1)(K11:conj (k 1 1)= -k 0 0):
    (S 0 1*T 0 1)*conj (sixTerms a b S T u v h k)=sixTerms a b S T u v h k:=by
  have H:=full_conj h H00 H01 H10 H11
  have K:=full_conj k K00 K01 K10 K11
  unfold sixTerms
  simp [map_add,map_sub,map_mul,map_div,H,K,A0,A1,B0,B1,SU,SV,U,V,H00,H01,H10,H11,K00,K01,K10,K11]
  field_simp [SN,TN,UN,VN]
  ring

theorem phase_to_square {z s t:ℂ}(S:s≠0)(T:t≠0)(H:(s*t)*conj z=z):
    z^2/(s*t)=((‖z‖^2):ℝ):=by
  push_cast
  rw [←Complex.mul_conj']
  apply (div_eq_iff (mul_ne_zero S T)).mpr
  rw [show z*conj z*(s*t)=z*((s*t)*conj z) by ring,H,pow_two]

#print axioms six_term_phase
#print axioms phase_to_square
end AdS5CFT4.Perturbative.FermionPartition
