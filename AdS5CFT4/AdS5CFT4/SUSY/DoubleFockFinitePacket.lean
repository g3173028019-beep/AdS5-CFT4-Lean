import AdS5CFT4.SUSY.DoubletonGram
/-! Extend the actual two-singleton Bargmann coordinate/norm
theorem from a fixed derivative tower to any finite injective
occupation packet. No new inner product is introduced. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
open scoped TensorProduct
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def packet(s:ι→DoubleOcc)(c:ι→ℂ):DoubleFock:=∑i,c i • doubleBasis (s i)
theorem packet_coord(s:ι→DoubleOcc)(inj:Function.Injective s)(c:ι→ℂ)(i:ι):
 doubleCoord (s i) (packet s c)=c i:=by
 unfold packet
 simp only [map_sum,map_smul,doubleCoord_basis,smul_eq_mul]
 rw [sum_eq_single i]
 · simp
 · intro j hj hne;rw [if_neg (fun H=>hne (inj H)),mul_zero]
 · simp
theorem packet_support(s:ι→DoubleOcc)(c:ι→ℂ):
 (doubleBasis.repr (packet s c)).support⊆Finset.univ.image s:=by
 classical
 intro t ht
 by_contra H
 have E:∀i,s i≠t:=by intro i h;exact H (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
 have F:doubleCoord t (packet s c)=0:=by
  unfold packet
  simp_rw [map_sum,map_smul,doubleCoord_basis,if_neg (E _),smul_zero,sum_const_zero]
 exact (Finsupp.mem_support_iff.mp ht) F
theorem packet_norm(s:ι→DoubleOcc)(inj:Function.Injective s)(c:ι→ℂ):
 (doubleGram (packet s c) (packet s c)).re=∑i,doubleWeight (s i)*Complex.normSq (c i):=by
 classical
 rw [doubleGram_self]
 rw [sum_subset (packet_support s c)]
 · rw [sum_image (fun i _ j _ h=>inj h)]
   apply sum_congr rfl;intro i _
   change doubleWeight (s i)*Complex.normSq (doubleCoord (s i) (packet s c))=_
   rw [packet_coord s inj]
 · intro p hp hn
   have H:doubleBasis.repr (packet s c) p=0:=Finsupp.notMem_support_iff.mp hn
   simp [H]
theorem packet_eigen(s:ι→DoubleOcc)(c:ι→ℂ)(A:Module.End ℂ DoubleFock)(e:ℂ)
 (h:∀i,A (doubleBasis (s i))=e • doubleBasis (s i)):
 A (packet s c)=e • packet s c:=by
 unfold packet
 simp only [map_sum,map_smul,h,smul_sum]
 apply sum_congr rfl;intro i _
 rw [smul_comm]
#print axioms packet_norm
#print axioms packet_eigen
end AdS5CFT4.SUSY.Singleton
