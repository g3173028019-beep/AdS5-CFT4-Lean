import AdS5CFT4.Moduli.TenS5SL3Block
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def npartner(g:Pair15)(n:BIdx):BIdx:=newLabel (jPartner g (oldLabel n))
def nweight(g:Pair15)(n:BIdx):ℝ:=bs (npartner g n)*(jSign g (oldLabel n):ℝ)*bs n
lemma actual_npartner_invol(g:Pair15)(n:BIdx):npartner g (npartner g n)=n:=by unfold npartner;rw [cert_SL3_labels.2,cert_j_invol,cert_SL3_labels.1]
/-- Actual ordinary SO6 gauge J in signed multiplicity basis. -/
theorem actual_pull_gauge(g:Pair15):signedPull (ordinaryJ g)=mono (npartner g) (nweight g):=by
 ext i j;unfold signedPull ordinaryJ mono nweight
 by_cases h:i=npartner g j
 · subst i;have H:oldLabel (npartner g j)=jPartner g (oldLabel j):=by unfold npartner;rw [cert_SL3_labels.2]
   rw [H,if_pos rfl,if_pos rfl]
 · have H:oldLabel i≠jPartner g (oldLabel j):=by intro E;apply h;unfold npartner;rw [←E,cert_SL3_labels.1]
   simp [h,H]
/-- True lower block column contraction; one singleton or exactly
three original axial multiplicity slots. -/
lemma actual_block_col(c:ℝ)(P Q:Mat3)(n:BIdx)(f:BIdx→ℝ):(∑r:BIdx,f r*blockMat c P Q r n)=match n with
 | .inl a=>f (.inl a)*c
 | .inr (i,t)=>∑s:Tri,f (.inr (i,s))*atHalf P Q i s t:=by
 rw [Fintype.sum_sum_type]
 cases n with
 | inl a=>
   simp only [blockMat,mul_zero,Finset.sum_const_zero,add_zero]
   rw [sum_eq_single a]
   · simp
   · intro x _ hx;simp [hx]
   · simp
 | inr u=>
   rcases u with ⟨i,t⟩
   simp only [blockMat,mul_zero,Finset.sum_const_zero,zero_add]
   rw [Fintype.sum_prod_type,sum_eq_single i]
   · simp
   · intro x _ hx;simp [hx]
   · simp
/-- Original BHS potential trace, literal signed block reduction. -/
def sectorGaugeTrace(P Q:Mat3)(g:Pair15):ℝ:=(ordinaryJ g*sectorUpper P Q*(ordinaryJ g)ᵀ*sectorLower P Q).trace
def traceAtom(P Q:Mat3)(g:Pair15)(n m:BIdx):ℝ:=nweight g (npartner g n)*blockMat 1 P Q (npartner g n) (npartner g m)*nweight g (npartner g m)*blockMat 1 Q P m n
def traceRead(P Q:Mat3)(g:Pair15):ℝ:=
 (∑a:Tri×Tri,nweight g (npartner g (.inl a))*blockMat 1 P Q (npartner g (.inl a)) (npartner g (.inl a))*nweight g (npartner g (.inl a)))+
 (∑i:Axis,∑t:Tri,∑s:Tri,traceAtom P Q g (.inr (i,t)) (.inr (i,s)))
theorem actual_sector_gauge_trace_read(P Q:Mat3)(g:Pair15):sectorGaugeTrace P Q g=traceRead P Q g:=by
 unfold sectorGaugeTrace
 rw [←actual_pull_trace (ordinaryJ g*sectorUpper P Q*(ordinaryJ g)ᵀ*sectorLower P Q)]
 simp only [actual_pull_mul,actual_pull_upper,actual_pull_lower,actual_pull_transpose,actual_pull_gauge]
 change (∑n:BIdx,∑m:BIdx,(mono (npartner g) (nweight g)*blockMat 1 P Q*(mono (npartner g) (nweight g))ᵀ) n m*blockMat 1 Q P m n)=_
 simp_rw [actual_mono_sandwich _ _ (actual_npartner_invol g)]
 change (∑n:BIdx,∑m:BIdx,traceAtom P Q g n m)=_
 have A(a:Tri×Tri):(∑m:BIdx,traceAtom P Q g (.inl a) m)=nweight g (npartner g (.inl a))*blockMat 1 P Q (npartner g (.inl a)) (npartner g (.inl a))*nweight g (npartner g (.inl a)):=by
   unfold traceAtom
   rw [actual_block_col 1 Q P (.inl a) (fun m=>nweight g (npartner g (.inl a))*blockMat 1 P Q (npartner g (.inl a)) (npartner g m)*nweight g (npartner g m))]
   ring
 have B(i:Axis)(t:Tri):(∑m:BIdx,traceAtom P Q g (.inr (i,t)) m)=(∑s:Tri,traceAtom P Q g (.inr (i,t)) (.inr (i,s))):=by
   unfold traceAtom
   rw [actual_block_col 1 Q P (.inr (i,t)) (fun m=>nweight g (npartner g (.inr (i,t)))*blockMat 1 P Q (npartner g (.inr (i,t))) (npartner g m)*nweight g (npartner g m))]
   simp [blockMat]
 have C:(∑u:Axis×Tri,∑m:BIdx,traceAtom P Q g (.inr u) m)=(∑i:Axis,∑t:Tri,∑s:Tri,traceAtom P Q g (.inr (i,t)) (.inr (i,s))):=by
   rw [Fintype.sum_prod_type]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro t _;exact B i t
 rw [Fintype.sum_sum_type,C]
 unfold traceRead;simp_rw [A]
#print axioms actual_pull_gauge
#print axioms actual_block_col
#print axioms actual_sector_gauge_trace_read
end AdS5CFT4.Moduli.ChiralSL3
