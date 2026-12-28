import AdS5CFT4.Moduli.TenS5ChiralE6CubicCert0
import AdS5CFT4.Moduli.TenS5ChiralE6CubicCert1
import AdS5CFT4.Moduli.TenS5ChiralE6CubicCert2
import AdS5CFT4.Moduli.TenS5ChiralE6CubicCertTensor
import AdS5CFT4.Moduli.TenS5ChiralE6CubicTransform
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
lemma cert_sorted_gauge(g:Pair15):∀j k:Idx,sortedCubicOK (.inl g) j k:=by
 have H(q:Fin 3)(r:Fin 5):∀j k:Idx,sortedCubicOK (.inl (gaugeGroup q r)) j k:=by
   fin_cases q <;>first | exact cert_sorted_g0 r | exact cert_sorted_g1 r | exact cert_sorted_g2 r
 let q:Fin 3:=⟨g.val/5,by omega⟩
 let r:Fin 5:=⟨g.val%5,by omega⟩
 have E:gaugeGroup q r=g:=by apply Fin.ext;change 5*(g.val/5)+g.val%5=g.val;omega
 rw [←E];exact H q r
lemma cert_sorted_all(i j k:Idx)(h1:cubicRank i≤cubicRank j)(h2:cubicRank j≤cubicRank k):cubicOK i j k:=by
 cases i with
 | inl g=>exact cert_sorted_gauge g j k h1 h2
 | inr n=>exact cert_sorted_tensor n.1 n.2 j k h1 h2
/-- True finite cubic identity, any ordered slots. Only one sorted
representative per permutation is needed by actual d-symmetry. -/
theorem actual_mix_preserves(a b:ℝ)(h:2*a+a^2-b^2=0)(i j k:Idx):transformedD (mixMatrix a b) i j k=dR i j k:=by
 have S(u v w:Idx)(hu:cubicRank u≤cubicRank v)(hv:cubicRank v≤cubicRank w):transformedD (mixMatrix a b) u v w=dR u v w:=actual_mix_preserves_of_cert a b u v w h (cert_sorted_all u v w hu hv)
 rcases le_total (cubicRank i) (cubicRank j) with hij|hji
 · rcases le_total (cubicRank j) (cubicRank k) with hjk|hkj
   · exact S i j k hij hjk
   · rcases le_total (cubicRank i) (cubicRank k) with hik|hki
     · rw [actual_transform_swap23 a b i j k,dR_swap23 i j k];exact S i k j hik hkj
     · rw [actual_transform_swap23 a b i j k,dR_swap23 i j k,actual_transform_swap12 a b i k j,dR_swap12 i k j];exact S k i j hki hij
 · rcases le_total (cubicRank i) (cubicRank k) with hik|hki
   · rw [actual_transform_swap12 a b i j k,dR_swap12 i j k];exact S j i k hji hik
   · rcases le_total (cubicRank j) (cubicRank k) with hjk|hkj
     · rw [actual_transform_swap12 a b i j k,dR_swap12 i j k,actual_transform_swap23 a b j i k,dR_swap23 j i k];exact S j k i hjk hki
     · rw [actual_transform_swap12 a b i j k,dR_swap12 i j k,actual_transform_swap23 a b j i k,dR_swap23 j i k,actual_transform_swap12 a b j k i,dR_swap12 j k i];exact S k j i hkj hji
/-- Finite selected boost really preserves the original E6 cubic,
not just an assumed algebra generator. Inverse/symmetry already
proved. Group interpretation uses standard E6 d-preserving rep. -/
theorem actual_boost_preserves_d(χ:ℝ)(i j k:Idx):transformedD (boost χ) i j k=dR i j k:=by
 unfold boost;apply actual_mix_preserves;nlinarith [cosh_sq_sub_sinh_sq χ]
def physicalD(i j k:Idx):ℝ:=dR i j k/Real.sqrt 10
def transformedPhysicalD(A:M27)(i j k:Idx):ℝ:=∑u:Idx,(∑v:Idx,(∑w:Idx,physicalD u v w*A w k)*A v j)*A u i
lemma actual_physical_d_read(A:M27)(i j k:Idx):transformedPhysicalD A i j k=transformedD A i j k/Real.sqrt 10:=by
 unfold transformedPhysicalD transformedD physicalD;simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
 simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
 simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
theorem actual_boost_preserves_physical_d(χ:ℝ)(i j k:Idx):transformedPhysicalD (boost χ) i j k=physicalD i j k:=by rw [actual_physical_d_read,actual_boost_preserves_d];rfl
#print axioms cert_sorted_all
#print axioms actual_mix_preserves
#print axioms actual_boost_preserves_d
#print axioms actual_boost_preserves_physical_d
end AdS5CFT4.Moduli.ChiralE6
