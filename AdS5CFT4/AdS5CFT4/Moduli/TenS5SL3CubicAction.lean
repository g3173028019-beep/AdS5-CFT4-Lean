import AdS5CFT4.Moduli.TenS5SL3CubicContracts
import AdS5CFT4.Moduli.TenS5ChiralE6CubicOrder
import AdS5CFT4.Moduli.TenS5SL3SectorCertMix
import AdS5CFT4.Moduli.TenS5SL3SectorCertLow
import AdS5CFT4.Moduli.TenS5SL3SectorCertHigh
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
lemma actual_signed_sectorD(n m k:BIdx):signedD n m k=sectorD n m k:=by
 cases n with
 | inl a=>exact cert_sectorD_mixed a.1 a.2 m k
 | inr a =>
   rcases a with ⟨i,t⟩
   by_cases h:i<3
   · have E:lowAxis (subAxis i)=i:=by apply Fin.ext;change i.val%3=i.val;have hi:i.val<3:=h;omega
     simpa only [E] using cert_sectorD_low (subAxis i) t m k
   · have E:highAxis (subAxis i)=i:=by apply Fin.ext;change i.val%3+3=i.val;have hi:¬i.val<3:=h;omega
     simpa only [E] using cert_sectorD_high (subAxis i) t m k
def sR(i j k:BIdx):ℝ:=(sectorD i j k:ℝ)
lemma actual_sR_swap12(i j k:BIdx):sR i j k=sR j i k:=by
 have H:sectorD i j k=sectorD j i k:=by rw [←actual_signed_sectorD i j k,←actual_signed_sectorD j i k];unfold signedD;rw [actual_dSymbol_swap12 (oldLabel i) (oldLabel j) (oldLabel k)];ring
 unfold sR;rw [H]
lemma actual_sR_swap23(i j k:BIdx):sR i j k=sR i k j:=by
 have H:sectorD i j k=sectorD i k j:=by rw [←actual_signed_sectorD i j k,←actual_signed_sectorD i k j];unfold signedD;rw [actual_dSymbol_swap23 (oldLabel i) (oldLabel j) (oldLabel k)];ring
 unfold sR;rw [H]
def sectorTransform(A:BMat)(i j k:BIdx):ℝ:=∑u:BIdx,(∑v:BIdx,(∑w:BIdx,sR u v w*A w k)*A v j)*A u i
lemma actual_sTransform_swap12(A:BMat)(i j k:BIdx):sectorTransform A i j k=sectorTransform A j i k:=by
 unfold sectorTransform;simp_rw [sum_mul];rw [sum_comm]
 apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;apply sum_congr rfl;intro w _
 rw [actual_sR_swap12 v u w];ring
lemma actual_sTransform_swap23(A:BMat)(i j k:BIdx):sectorTransform A i j k=sectorTransform A i k j:=by
 unfold sectorTransform;simp_rw [sum_mul]
 apply sum_congr rfl;intro u _;rw [sum_comm]
 apply sum_congr rfl;intro v _;apply sum_congr rfl;intro w _
 rw [actual_sR_swap23 u w v];ring
lemma actual_sR_pair(m:Tri×Tri)(i j:Axis)(p q:Tri):sR (.inl m) (.inr (i,p)) (.inr (j,q))=if axisPairGood m i j then (if p=q then 1 else 0) else 0:=by
 change ((sectorPairD m (i,p) (j,q):ℤ):ℝ)=_
 rw [actual_sectorPairD];by_cases h:axisPairGood m i j <;>by_cases z:p=q <;>simp [h,z]
lemma actual_sR_axial(i j k:Axis)(p q r:Tri):sR (.inr (i,p)) (.inr (j,q)) (.inr (k,r))=if sameHalf i j∧sameHalf i k then (eps3Z (subAxis i) (subAxis j) (subAxis k):ℝ)*(eps3Z p q r:ℝ) else 0:=by
 by_cases h:sameHalf i j∧sameHalf i k <;> simp [sR,sectorD,h,Int.cast_mul]
lemma actual_three_mixed_cubic(P Q:Mat3)(a b c:Tri×Tri):sectorTransform (blockMat 1 P Q) (.inl a) (.inl b) (.inl c)=sR (.inl a) (.inl b) (.inl c):=by unfold sectorTransform;simp_rw [actual_block_col];simp
lemma actual_two_mixed_cubic(P Q:Mat3)(a b:Tri×Tri)(i:Axis)(t:Tri):sectorTransform (blockMat 1 P Q) (.inl a) (.inl b) (.inr (i,t))=sR (.inl a) (.inl b) (.inr (i,t)):=by unfold sectorTransform;simp_rw [actual_block_col];simp [sR,sectorD]
/-- Actual I/J dual pairing for symmetric inverse P,Q. -/
theorem actual_one_mixed_cubic(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(m:Tri×Tri)(i j:Axis)(p q:Tri):sectorTransform (blockMat 1 P Q) (.inl m) (.inr (i,p)) (.inr (j,q))=sR (.inl m) (.inr (i,p)) (.inr (j,q)):=by
 unfold sectorTransform;simp_rw [actual_block_col];simp only [mul_one,actual_sR_pair]
 by_cases h:axisPairGood m i j
 · simp only [if_pos h]
   rcases h with ⟨hi,hj,_,_⟩|⟨hj,hi,_,_⟩
   · simpa [atHalf,hi,not_lt_of_ge hj,dualContract] using actual_dualContract P Q symP hPQ p q
   · simpa [atHalf,hj,not_lt_of_ge hi,dualContract] using actual_dualContract Q P symQ hQP p q
 · simp [h]
/-- Actual same-half determinant invariance. -/
theorem actual_three_axial_cubic(P Q:Mat3)(dp:P.det=1)(dq:Q.det=1)(i j k:Axis)(p q r:Tri):sectorTransform (blockMat 1 P Q) (.inr (i,p)) (.inr (j,q)) (.inr (k,r))=sR (.inr (i,p)) (.inr (j,q)) (.inr (k,r)):=by
 unfold sectorTransform;simp_rw [actual_block_col,actual_sR_axial]
 by_cases h:sameHalf i j∧sameHalf i k
 · simp only [if_pos h]
   have H1:i<3↔j<3:=h.1
   have H2:i<3↔k<3:=h.2
   have A:atHalf P Q j=atHalf P Q i:=by
     unfold atHalf;by_cases z:i<3
     · rw [if_pos (H1.mp z),if_pos z]
     · have H:¬j<3:=fun J=>z (H1.mpr J);rw [if_neg H,if_neg z]
   have B:atHalf P Q k=atHalf P Q i:=by
     unfold atHalf;by_cases z:i<3
     · rw [if_pos (H2.mp z),if_pos z]
     · have H:¬k<3:=fun J=>z (H2.mpr J);rw [if_neg H,if_neg z]
   rw [A,B,actual_eps_factor,actual_epsContract_det]
   have D:(atHalf P Q i).det=1:=by unfold atHalf;split_ifs <;>assumption
   rw [D,one_mul]
 · simp [h]
/-- True full five-scalar SL3 block cubic, all 27 labels. -/
theorem actual_SL3_block_preserves(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(i j k:BIdx):sectorTransform (blockMat 1 P Q) i j k=sR i j k:=by
 cases i with
 | inl a=>cases j with
   | inl b=>cases k with
     | inl c=>exact actual_three_mixed_cubic P Q a b c
     | inr c=>exact actual_two_mixed_cubic P Q a b c.1 c.2
   | inr b=>cases k with
     | inl c=>rw [actual_sTransform_swap23,actual_sR_swap23];exact actual_two_mixed_cubic P Q a c b.1 b.2
     | inr c=>exact actual_one_mixed_cubic P Q symP symQ hPQ hQP a b.1 c.1 b.2 c.2
 | inr a=>cases j with
   | inl b=>cases k with
     | inl c=>rw [actual_sTransform_swap12,actual_sR_swap12,actual_sTransform_swap23,actual_sR_swap23];exact actual_two_mixed_cubic P Q b c a.1 a.2
     | inr c=>rw [actual_sTransform_swap12,actual_sR_swap12];exact actual_one_mixed_cubic P Q symP symQ hPQ hQP b a.1 c.1 a.2 c.2
   | inr b=>cases k with
     | inl c=>rw [actual_sTransform_swap23,actual_sR_swap23,actual_sTransform_swap12,actual_sR_swap12];exact actual_one_mixed_cubic P Q symP symQ hPQ hQP c a.1 b.1 a.2 b.2
     | inr c=>exact actual_three_axial_cubic P Q dp dq a.1 b.1 c.1 a.2 b.2 c.2
#print axioms actual_signed_sectorD
#print axioms actual_one_mixed_cubic
#print axioms actual_three_axial_cubic
#print axioms actual_SL3_block_preserves
end AdS5CFT4.Moduli.ChiralSL3
