import AdS5CFT4.Protected.PlanarSPOStructureProduct

/-! Arbitrary fixed positive-charge multi-SPO words: actual finite-rank
packet expansions multiply via literal block permutations, and all
noncanonical packet coefficients vanish in the fixed-charge large-N
limit. Product labels are genuine multisets of cycle lengths. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Protected.ExtremeTrace (block_type each_type cyclePart)
open AdS4CFT3.M2AllRankTraceGram (TraceType blockTrace)
open scoped Classical Topology
local instance spoWordFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance spoWordDec(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def wordShape(ks:List ℕ):Shape ks.sum:=shape (wordTrace ks)

theorem word_shape_cons(a:ℕ)(ks:List ℕ):
 wordShape (a::ks)=productShape (singleShape a) (wordShape ks):=by
 apply Subtype.ext
 rw [product_shape_type]
 change (wordTrace (a::ks)).cycleType=(finRotate a).cycleType+(wordTrace ks).cycleType
 change (blockTrace (finRotate a) (wordTrace ks)).cycleType=_
 exact block_type (finRotate a) (wordTrace ks)

theorem word_shape_type(ks:List ℕ)(hp:∀k∈ks,2≤k):(wordShape ks).val=(ks:Multiset ℕ):=by
 induction ks with
 | nil=>
  change (1:TraceType 0).cycleType=0
  simp
 | cons a ks IH=>
  rw [word_shape_cons,product_shape_type]
  have E:2≤a:=hp a (by simp)
  change (finRotate a).cycleType+(wordShape ks).val=_
  rw [each_type,cyclePart,if_pos E,IH (fun k hk=>hp k (by simp [hk]))]
  rfl

def wordPacket: (ks:List ℕ)→(N:ℕ)→Shape ks.sum→ℂ
 | [],_=>shapeDelta (wordShape [])
 | a::ks,N=>fuseCoeff (monicCoeff a N) (wordPacket ks N)

def multiWord(N:ℕ)(ks:List ℕ):P N:=(ks.map (projectedSingle N)).prod

theorem fixed_word_packet_limit(ks:List ℕ)(hp:∀k∈ks,2≤k)(i:Shape ks.sum):
 Tendsto (fun N:ℕ=>wordPacket ks N i) atTop (𝓝 (shapeDelta (wordShape ks) i)):=by
 induction ks with
 | nil=>exact tendsto_const_nhds
 | cons a ks IH=>
  rw [word_shape_cons]
  change Tendsto (fun N=>fuseCoeff (monicCoeff a N) (wordPacket ks N) i) atTop _
  exact fuse_coeff_limit (monicCoeff a) (wordPacket ks) (singleShape a) (wordShape ks)
    (monic_coeff_limit a (hp a (by simp))) (fun j=>IH (fun k hk=>hp k (by simp [hk])) j) i

theorem actual_word_packet_eventual(ks:List ℕ)(hp:∀k∈ks,2≤k):
 ∀ᶠ N:ℕ in atTop,tracePacket ks.sum N (wordPacket ks N)=multiWord N ks:=by
 induction ks with
 | nil=>
  filter_upwards [] with N
  rw [wordPacket,packet_delta,traceOf,wordShape,rep_literal,←actual_word_literal N [] (by simp)]
  rfl
 | cons a ks IH=>
  filter_upwards [eventual_gram_invertible a,eventually_ge_atTop a,IH (fun k hk=>hp k (by simp [hk]))] with N hdet hN H
  change tracePacket (a+ks.sum) N (fuseCoeff (monicCoeff a N) (wordPacket ks N))=multiWord N (a::ks)
  rw [actual_packet_product a ks.sum N (monicCoeff a N) (wordPacket ks N),exact_monic_packet (hp a (by simp)) hN hdet,H]
  rfl

def wordShapeAt(p:ℕ)(ks:List ℕ)(h:ks.sum=p):Shape p:=h ▸ wordShape ks
def wordPacketAt(p:ℕ)(ks:List ℕ)(h:ks.sum=p)(N:ℕ):Shape p→ℂ:=h ▸ wordPacket ks N

lemma shape_at_type(p:ℕ)(ks:List ℕ)(h:ks.sum=p)(hp:∀k∈ks,2≤k):
 (wordShapeAt p ks h).val=(ks:Multiset ℕ):=by
 subst p;exact word_shape_type ks hp

lemma word_at_limit(p:ℕ)(ks:List ℕ)(h:ks.sum=p)(hp:∀k∈ks,2≤k)(i:Shape p):
 Tendsto (fun N:ℕ=>wordPacketAt p ks h N i) atTop (𝓝 (shapeDelta (wordShapeAt p ks h) i)):=by
 subst p;exact fixed_word_packet_limit ks hp i

lemma word_at_eventual(p:ℕ)(ks:List ℕ)(h:ks.sum=p)(hp:∀k∈ks,2≤k):
 ∀ᶠ N:ℕ in atTop,tracePacket p N (wordPacketAt p ks h N)=multiWord N ks:=by
 subst p;exact actual_word_packet_eventual ks hp

#print axioms word_shape_type
#print axioms fixed_word_packet_limit
#print axioms actual_word_packet_eventual
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
