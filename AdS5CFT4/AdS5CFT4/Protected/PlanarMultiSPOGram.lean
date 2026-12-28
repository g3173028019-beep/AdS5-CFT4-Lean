import AdS5CFT4.Protected.PlanarSPOWordPacket

/-! Actual finite-color Gaussian multiparticle SPO Gram tends at
fixed total charge to the independently measured permutation
centralizer diagonal z_lambda. This is not a claim that finite-N
multiparticle SPOs are orthogonal; all finite-rank packet
coefficients are retained before the limit. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Protected.Planar (leading_self)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical Topology ComplexConjugate
local instance multiGramFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance multiGramDec(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

theorem actual_packet_pair(p N:ℕ)(a b:Shape p→ℂ):
 Gaussian.inner (tracePacket p N a) (tracePacket p N b)/(N:ℂ)^p=
 ∑i:Shape p,∑j:Shape p,conj (a i)*b j*gramScale p N i j:=by
 unfold tracePacket
 simp_rw [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,Finset.sum_div]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 unfold gramScale
 ring

theorem packet_pair_limit(p:ℕ)(A B:ℕ→Shape p→ℂ)(s t:Shape p)
 (ha:∀i,Tendsto (fun N=>A N i) atTop (𝓝 (shapeDelta s i)))
 (hb:∀j,Tendsto (fun N=>B N j) atTop (𝓝 (shapeDelta t j))):
 Tendsto (fun N:ℕ=>Gaussian.inner (tracePacket p N (A N)) (tracePacket p N (B N))/(N:ℂ)^p)
   atTop (𝓝 (limitGram p s t)):=by
 have L(i j:Shape p):Tendsto (fun N:ℕ=>gramScale p N i j) atTop (𝓝 (limitGram p i j)):=
  (continuous_apply_apply i j).continuousAt.tendsto.comp (actual_gram_limit p)
 have E(i j:Shape p):Tendsto (fun N:ℕ=>conj (A N i)*B N j*gramScale p N i j) atTop
   (𝓝 (conj (shapeDelta s i)*shapeDelta t j*limitGram p i j)):=by
  have H:=Complex.continuous_conj.continuousAt.tendsto.comp (ha i)
  exact (H.mul (hb j)).mul (L i j)
 have Q:=tendsto_finsetSum (univ:Finset (Shape p)) (fun i _=>
  tendsto_finsetSum (univ:Finset (Shape p)) (fun j _=>E i j))
 have Z:(∑i:Shape p,∑j:Shape p,conj (shapeDelta s i)*shapeDelta t j*limitGram p i j)=limitGram p s t:=by
  rw [sum_eq_single s]
  · rw [sum_eq_single t]
    · simp [shapeDelta]
    · intro j hj hne;simp [shapeDelta,hne]
    · simp
  · intro i hi hne;simp [shapeDelta,hne]
  · simp
 rw [Z] at Q
 apply Q.congr
 intro N
 exact (actual_packet_pair _ _ _ _).symm

def fockNorm(ks:List ℕ):ℕ:=ks.prod*∏d∈ks.toFinset,(ks.count d).factorial

lemma actual_word_shape_norm(p:ℕ)(ks:List ℕ)(h:ks.sum=p)(hp:∀k∈ks,2≤k):
 shapeLead (wordShapeAt p ks h)=(fockNorm ks:ℂ):=by
 unfold shapeLead fockNorm
 rw [leading_self,rep_type,shape_at_type p ks h hp]
 have E:((ks:Multiset ℕ)).sum=p:=by simpa using h
 rw [E,Nat.sub_self,Nat.factorial_zero,one_mul]
 simp

lemma actual_word_shape_eq(p:ℕ)(ks ls:List ℕ)(hk:ks.sum=p)(hl:ls.sum=p)
 (K:∀k∈ks,2≤k)(L:∀k∈ls,2≤k):
 wordShapeAt p ks hk=wordShapeAt p ls hl↔(ks:Multiset ℕ)=(ls:Multiset ℕ):=by
 constructor
 · intro h
   have E:=congrArg Subtype.val h
   rwa [shape_at_type p ks hk K,shape_at_type p ls hl L] at E
 · intro h
   apply Subtype.ext
   rwa [shape_at_type p ks hk K,shape_at_type p ls hl L]

theorem actual_fixed_multiSPO_planar(p:ℕ)(ks ls:List ℕ)(hk:ks.sum=p)(hl:ls.sum=p)
 (K:∀k∈ks,2≤k)(L:∀k∈ls,2≤k):
 Tendsto (fun N:ℕ=>Gaussian.inner (multiWord N ks) (multiWord N ls)/(N:ℂ)^p) atTop
   (𝓝 (if (ks:Multiset ℕ)=(ls:Multiset ℕ) then (fockNorm ks:ℂ) else 0)):=by
 have H:=packet_pair_limit p (wordPacketAt p ks hk) (wordPacketAt p ls hl)
   (wordShapeAt p ks hk) (wordShapeAt p ls hl)
   (word_at_limit p ks hk K) (word_at_limit p ls hl L)
 have Q:limitGram p (wordShapeAt p ks hk) (wordShapeAt p ls hl)=
   if (ks:Multiset ℕ)=(ls:Multiset ℕ) then (fockNorm ks:ℂ) else 0:=by
  by_cases h:(ks:Multiset ℕ)=(ls:Multiset ℕ)
  · have E:wordShapeAt p ks hk=wordShapeAt p ls hl:=(actual_word_shape_eq p ks ls hk hl K L).mpr h
    conv_lhs => rw [←E]
    rw [limitGram,Matrix.diagonal_apply_eq,if_pos h,actual_word_shape_norm p ks hk K]
  · rw [if_neg h,limitGram,Matrix.diagonal_apply_ne _ (fun e=>h ((actual_word_shape_eq p ks ls hk hl K L).mp e))]
 rw [Q] at H
 apply H.congr'
 filter_upwards [word_at_eventual p ks hk K,word_at_eventual p ls hl L] with N A B
 rw [A,B]

#print axioms actual_packet_pair
#print axioms actual_word_shape_norm
#print axioms actual_fixed_multiSPO_planar
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
