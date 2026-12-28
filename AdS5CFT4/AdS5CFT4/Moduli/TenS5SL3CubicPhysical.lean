import AdS5CFT4.Moduli.TenS5SL3CubicAction
import AdS5CFT4.Moduli.TenS5ChiralE6CubicPreserve
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Matrix Finset ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
lemma actual_sR_signed(i j k:BIdx):sR i j k=bs i*bs j*bs k*dR (oldLabel i) (oldLabel j) (oldLabel k):=by
 unfold sR bs dR;rw [←actual_signed_sectorD];unfold signedD;push_cast;ring
lemma actual_reindex_triple(f:Idx→Idx→Idx→ℝ):(∑i:Idx,∑j:Idx,∑k:Idx,f i j k)=∑i:BIdx,∑j:BIdx,∑k:BIdx,f (oldLabel i) (oldLabel j) (oldLabel k):=by
 calc _=∑i:BIdx,∑j:Idx,∑k:Idx,f (oldLabel i) j k:=(Equiv.sum_comp sectorEquiv (fun i=>∑j:Idx,∑k:Idx,f i j k)).symm
      _=∑i:BIdx,∑j:BIdx,∑k:Idx,f (oldLabel i) (oldLabel j) k:=by
        apply sum_congr rfl;intro i _;exact (Equiv.sum_comp sectorEquiv (fun j=>∑k:Idx,f (oldLabel i) j k)).symm
      _=_:=by apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;exact (Equiv.sum_comp sectorEquiv (fun k=>f (oldLabel i) (oldLabel j) k)).symm
/-- Literal original cubic transforms in actual signed 27 basis;
no assumed E6 equivariance theorem. -/
theorem actual_signed_transform(A:BMat)(i j k:BIdx):transformedD (signedPush A) (oldLabel i) (oldLabel j) (oldLabel k)=bs i*bs j*bs k*sectorTransform A i j k:=by
 unfold transformedD sectorTransform
 simp_rw [Finset.sum_mul,Finset.mul_sum]
 rw [actual_reindex_triple]
 simp_rw [signedPush,cert_SL3_labels.1]
 apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;apply sum_congr rfl;intro w _
 rw [actual_sR_signed];ring
/-- Actual full finite SL3 scalar matrix in original 27 cubic
representation, on arbitrary symmetric inverse det-one P/Q. -/
theorem actual_sector_original_d(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(i j k:Idx):transformedD (sectorUpper P Q) i j k=dR i j k:=by
 have H:=actual_signed_transform (blockMat 1 P Q) (newLabel i) (newLabel j) (newLabel k)
 rw [cert_SL3_labels.2,cert_SL3_labels.2,cert_SL3_labels.2,actual_SL3_block_preserves P Q symP symQ hPQ hQP dp dq] at H
 unfold sectorUpper;rw [H,actual_sR_signed,cert_SL3_labels.2,cert_SL3_labels.2,cert_SL3_labels.2]
 calc _=(bs (newLabel i))^2*(bs (newLabel j))^2*(bs (newLabel k))^2*dR i j k:=by ring
      _=_:=by rw [actual_bs_square,actual_bs_square,actual_bs_square];ring
theorem actual_sector_physical_d(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(i j k:Idx):transformedPhysicalD (sectorUpper P Q) i j k=physicalD i j k∧transformedPhysicalD (sectorLower P Q) i j k=physicalD i j k:=by
 constructor
 · rw [actual_physical_d_read,actual_sector_original_d P Q symP symQ hPQ hQP dp dq];rfl
 · change transformedPhysicalD (sectorUpper Q P) i j k=_
   rw [actual_physical_d_read,actual_sector_original_d Q P symQ symP hQP hPQ dq dp];rfl
#print axioms actual_signed_transform
#print axioms actual_sector_original_d
#print axioms actual_sector_physical_d
end AdS5CFT4.Moduli.ChiralSL3
