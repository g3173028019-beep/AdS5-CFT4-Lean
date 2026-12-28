import AdS5CFT4.Protected.GauginoThreeFormHighest
/-! Complete chiral 10-dimensional symmetric matrix frame from the
actual Yukawa triples. The resolution of the identity includes the
correct off-diagonal symmetric normalization. In particular every
symmetric two-fundamental source can be lifted to a genuine chiral
ambient three-form, not just the chosen highest weight. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeForm
open AdS5CFT4.Protected.KK.InternalTwo AdS5CFT4.SUSY.Scalar
open Finset Complex Matrix
open scoped BigOperators ComplexConjugate Matrix
def gAllFrame(i j k l:Fin 4):GI:=∑I:Slot,if I.card=3 then gTriple I i j *star (gTriple I k l) else 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
lemma frame_GI:∀i j k l:Fin 4,gAllFrame i j k l=
 4*((if i=k ∧ j=l then 1 else 0)+(if i=l ∧ j=k then 1 else 0)):=by decide +kernel
theorem actual_frame(i j k l:Fin 4):
 (∑I:Slot,if I.card=3 then triple I i j*conj (triple I k l) else 0)=
 4*((if i=k ∧ j=l then 1 else 0)+(if i=l ∧ j=k then 1 else 0)):=by
 have H:=congrArg GaussianInt.toComplex (frame_GI i j k l)
 have E:GaussianInt.toComplex (gAllFrame i j k l)=
  (∑I:Slot,if I.card=3 then triple I i j*conj (triple I k l) else 0):=by
   unfold gAllFrame
   simp only [map_sum]
   apply sum_congr rfl;intro I _
   by_cases h:I.card=3 <;>simp [h,map_mul,gTriple_read,GaussianInt.toComplex_star]
 rw [E,map_mul,map_add,map_ofNat] at H
 split_ifs at H ⊢ <;>simpa using H
/-- Inverse map uses the physical Hermitian source pairing. -/
def inverseSource(M:FourByFour)(I:Slot):ℂ:= -(∑k:Fin 4,∑l:Fin 4,triple I k l*conj (M k l))
lemma inverse_chiral(M:FourByFour)(I:Slot)(h:I.card=3):
 (swapSign Iᶜ I:ℂ)*inverseSource M Iᶜ= -(Complex.I*inverseSource M I):=by
 unfold inverseSource
 rw [mul_neg,neg_inj]
 simp_rw [Finset.mul_sum,←mul_assoc,triple_chirality I h,neg_mul]
 rw [←Finset.sum_neg_distrib]
 simp_rw [←Finset.sum_neg_distrib]
 simp_rw [Finset.mul_sum]
 apply sum_congr rfl;intro k _
 apply sum_congr rfl;intro l _
 ring
lemma inverse_conj(M:FourByFour)(I:Slot):conj (inverseSource M I)= -(∑k:Fin 4,∑l:Fin 4,conj (triple I k l)*M k l):=by
 unfold inverseSource
 simp
lemma source_sum_swap(M:FourByFour)(i j:Fin 4):
 (∑I:Slot,if I.card=3 then triple I i j*(∑k:Fin 4,∑l:Fin 4,conj (triple I k l)*M k l) else 0)=
 ∑k:Fin 4,∑l:Fin 4,(∑I:Slot,if I.card=3 then triple I i j*conj (triple I k l) else 0)*M k l:=by
 have H(I:Slot):
  (if I.card=3 then triple I i j*(∑k:Fin 4,∑l:Fin 4,conj (triple I k l)*M k l) else 0)=
  ∑k:Fin 4,∑l:Fin 4,(if I.card=3 then triple I i j*conj (triple I k l) else 0)*M k l:=by
   by_cases h:I.card=3 <;>simp [h,Finset.mul_sum,mul_assoc]
 simp_rw [H]
 rw [sum_comm]
 apply sum_congr rfl;intro k _
 rw [sum_comm]
 simp_rw [sum_mul]
lemma symmetric_sum(M:FourByFour)(i j:Fin 4):
 (∑k:Fin 4,∑l:Fin 4,
   4*((if i=k ∧ j=l then 1 else 0)+(if i=l ∧ j=k then 1 else 0))*M k l)=4*(M i j+M j i):=by
 fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_four] <;>ring

theorem full_symmetric_source(M:FourByFour)(h:M.transpose=M)(i j:Fin 4):
 sourceMap (inverseSource M) i j=M i j:=by
 unfold sourceMap
 simp_rw [inverse_conj]
 have H(I:Slot):(if I.card=3 then (-(∑k:Fin 4,∑l:Fin 4,conj (triple I k l)*M k l))*triple I i j else 0)=
  -(if I.card=3 then triple I i j*(∑k:Fin 4,∑l:Fin 4,conj (triple I k l)*M k l) else 0):=by
   by_cases B:I.card=3 <;>simp [B,mul_comm]
 simp_rw [H,Finset.sum_neg_distrib,source_sum_swap,actual_frame,symmetric_sum]
 have HH:M j i=M i j:=congrFun (congrFun h i) j
 rw [HH];ring
end AdS5CFT4.Protected.Gaugino.ThreeForm
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.actual_frame
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.full_symmetric_source
