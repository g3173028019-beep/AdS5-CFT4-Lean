import AdS5CFT4.Protected.PlanarSPOExpansion
import AdS5CFT4.Protected.DoubleTraceCycles

/-! Actual product of trace-shape packets, retaining every finite
matrix trace identity by using literal block permutation products.
The finite convolution of their shape coefficients is continuous
at the fixed-charge large-rank limit, and the product of two
delta packets is the actual union-cycle type delta. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Protected.ExtremeTrace (block_type)
open AdS4CFT3.M2AllRankTraceGram (blockTrace)
open AdS4CFT3.M2ActualProtectedDiagonalBlockProduct (literal_block_product)
open scoped Classical Topology
local instance spoProductFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance spoProductDec(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def productShape{p q:ℕ}(s:Shape p)(t:Shape q):Shape (p+q):=shape (blockTrace (rep s) (rep t))

lemma product_shape_type{p q:ℕ}(s:Shape p)(t:Shape q):(productShape s t).val=s.val+t.val:=by
 change (blockTrace (rep s) (rep t)).cycleType=_
 rw [block_type,rep_type,rep_type]

lemma trace_productShape(N:ℕ){p q:ℕ}(s:Shape p)(t:Shape q):
 traceOf N (productShape s t)=traceOf N s*traceOf N t:=by
 rw [traceOf,productShape,rep_literal,literal_block_product]
 rfl

def packetLin(p N:ℕ):(Shape p→ℂ)→ₗ[ℂ]P N where
 toFun:=tracePacket p N
 map_add' a b:=by simp [tracePacket,Pi.add_apply,add_mul,sum_add_distrib]
 map_smul' c a:=by
  unfold tracePacket
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,smul_eq_C_mul,mul_sum,RingHom.id_apply]
  apply sum_congr rfl;intro i hi;ring

def fuseCoeff{p q:ℕ}(a:Shape p→ℂ)(b:Shape q→ℂ):Shape (p+q)→ℂ:=
 ∑s:Shape p,∑t:Shape q,(a s*b t) • shapeDelta (productShape s t)

theorem actual_packet_product(p q N:ℕ)(a:Shape p→ℂ)(b:Shape q→ℂ):
 tracePacket (p+q) N (fuseCoeff a b)=tracePacket p N a*tracePacket q N b:=by
 change packetLin (p+q) N (∑s:Shape p,∑t:Shape q,(a s*b t) • shapeDelta (productShape s t))=_
 simp only [map_sum,map_smul]
 change (∑s:Shape p,∑t:Shape q,(a s*b t) • tracePacket (p+q) N (shapeDelta (productShape s t)))=_
 simp only [packet_delta,trace_productShape,smul_eq_C_mul,map_mul]
 unfold tracePacket
 rw [sum_mul]
 apply sum_congr rfl;intro s hs
 rw [mul_sum]
 apply sum_congr rfl;intro t ht
 ring

lemma fuse_delta{p q:ℕ}(s:Shape p)(t:Shape q):
 fuseCoeff (shapeDelta s) (shapeDelta t)=shapeDelta (productShape s t):=by
 unfold fuseCoeff
 rw [sum_eq_single s]
 · rw [sum_eq_single t]
   · simp [shapeDelta]
   · intro b hb hne;simp [shapeDelta,hne]
   · simp
 · intro a ha hne;simp [shapeDelta,hne]
 · simp

theorem fuse_coeff_limit{p q:ℕ}(a:ℕ→Shape p→ℂ)(b:ℕ→Shape q→ℂ)
 (s:Shape p)(t:Shape q)
 (HA:∀i,Tendsto (fun N=>a N i) atTop (𝓝 (shapeDelta s i)))
 (HB:∀j,Tendsto (fun N=>b N j) atTop (𝓝 (shapeDelta t j)))(u:Shape (p+q)):
 Tendsto (fun N=>fuseCoeff (a N) (b N) u) atTop (𝓝 (shapeDelta (productShape s t) u)):=by
 have E(i:Shape p)(j:Shape q):Tendsto (fun N=>a N i*b N j*shapeDelta (productShape i j) u) atTop
   (𝓝 (shapeDelta s i*shapeDelta t j*shapeDelta (productShape i j) u)):=
  ((HA i).mul (HB j)).mul_const _
 have H:=tendsto_finsetSum (univ:Finset (Shape p)) (fun i _=>
  tendsto_finsetSum (univ:Finset (Shape q)) (fun j _=>E i j))
 have Q:(∑i:Shape p,∑j:Shape q,shapeDelta s i*shapeDelta t j*shapeDelta (productShape i j) u)=
   shapeDelta (productShape s t) u:=by
  rw [←fuse_delta s t]
  simp [fuseCoeff,Finset.sum_apply]
 rw [Q] at H
 simpa only [fuseCoeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H

#print axioms product_shape_type
#print axioms actual_packet_product
#print axioms fuse_coeff_limit
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
