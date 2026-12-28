import AdS5CFT4.SUSY.HarmonicMarkedHermitian
/-! For an actually orthonormal marked occupation family the
coordinate read is the measured Gram dual on the WHOLE Fock.
Thus any finite compression (even without invariant span)
of the real integrated angular Hamiltonian is Hermitian and
nonnegative. Closure is only required for an exact restricted
operator/spectrum, not for these genuine compression facts. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed Finset
open scoped Classical BigOperators

theorem dual_is_gram {K L:ℕ} (M:Mark K L) (h:orthonormal M) (u:LPair K L):
    dual M u=HarmonicPair.gramRight (vector M u) := by
  apply HarmonicPair.basis.ext
  intro o
  have E:=h u u
  rw [vector,HarmonicPair.gram_smul_left,HarmonicPair.gram_smul_right,
    HarmonicPair.gram_basis_read,if_pos rfl,if_pos rfl] at E
  have W:star (M.scale u)*(HarmonicPair.normWeight (M.read u):ℂ)=(M.scale u)⁻¹ := by
    calc
      _=(M.scale u)⁻¹ * (star (M.scale u)*(M.scale u*(HarmonicPair.normWeight (M.read u):ℂ))) := by
        field_simp [M.nonzero u]
      _=(M.scale u)⁻¹ := by rw [E,mul_one]
  change ((M.scale u)⁻¹ • HarmonicPair.basis.coord (M.read u)) (HarmonicPair.basis o)=
    HarmonicPair.gram (vector M u) (HarmonicPair.basis o)
  simp only [vector,LinearMap.smul_apply,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
    HarmonicPair.gram_smul_left,HarmonicPair.gram_basis_read]
  by_cases H:o=M.read u
  · subst o
    simpa using W.symm
  · simp [H,Ne.symm H]

theorem matrixRead_gram {K L:ℕ} (M:Mark K L) (h:orthonormal M) (A:HarmonicPair.PairOp)
    (u v:LPair K L):
    matrixRead M A u v=HarmonicPair.gram (vector M u) (A (vector M v)) := by
  change dual M u (A (vector M v))=_
  rw [dual_is_gram M h]
  rfl

theorem compressed_spinHerm {K L:ℕ} (M:Mark K L) (h:orthonormal M):
    spinHerm (fun u v=>matrixRead M HarmonicPair.integratedH u v) := by
  intro u v
  change star (matrixRead M HarmonicPair.integratedH u v)=matrixRead M HarmonicPair.integratedH v u
  rw [matrixRead_gram M h,matrixRead_gram M h,HarmonicPair.gram_hermitian,
    HarmonicPair.integrated_Adj (vector M v) (vector M u)]

lemma pair_gram_sum_right {ι:Type*} (s:Finset ι) (f:ι→HarmonicPair.PairFock) (v:HarmonicPair.PairFock):
    HarmonicPair.gram v (∑i∈s,f i)=∑i∈s,HarmonicPair.gram v (f i) := by
  exact map_sum (HarmonicPair.gramRight v) f s

lemma pair_gram_sum_left {ι:Type*} (s:Finset ι) (f:ι→HarmonicPair.PairFock) (v:HarmonicPair.PairFock):
    HarmonicPair.gram (∑i∈s,f i) v=∑i∈s,HarmonicPair.gram (f i) v := by
  rw [←HarmonicPair.gram_hermitian,pair_gram_sum_right]
  change (starRingEnd ℂ) (∑i∈s,HarmonicPair.gram v (f i))=_
  simp only [map_sum,starRingEnd_apply,HarmonicPair.gram_hermitian]

theorem compressed_positive {K L:ℕ} (M:Mark K L) (h:orthonormal M)
    (z:LPair K L→ℂ) :
    0≤(∑u:LPair K L,∑v:LPair K L,star (z u)*matrixRead M HarmonicPair.integratedH u v*z v).re := by
  have G:=HarmonicPair.integrated_nonneg (∑u:LPair K L,z u • vector M u)
  rw [map_sum,pair_gram_sum_left] at G
  simp only [map_smul,pair_gram_sum_right,HarmonicPair.gram_smul_left,
    HarmonicPair.gram_smul_right,←matrixRead_gram M h,mul_sum] at G
  have E:(∑u:LPair K L,∑v:LPair K L,star (z u)*matrixRead M HarmonicPair.integratedH u v*z v)=
      ∑u:LPair K L,∑v:LPair K L,z v*(star (z u)*matrixRead M HarmonicPair.integratedH u v) := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  rw [E]
  exact G

theorem compressed_full_H_adjoint {K L N m:ℕ} (M:Mark K L) (h:orthonormal M)
    (u v:TraceQuot K L N m):
    quotientGram (physicalH (fun i j=>matrixRead M HarmonicPair.integratedH i j) u) v=
      quotientGram u (physicalH (fun i j=>matrixRead M HarmonicPair.integratedH i j) v) :=
  physical_adjoint _ (compressed_spinHerm M h) u v

#print axioms dual_is_gram
#print axioms compressed_spinHerm
#print axioms compressed_positive
#print axioms compressed_full_H_adjoint
end AdS5CFT4.SUSY.MarkedAngular
