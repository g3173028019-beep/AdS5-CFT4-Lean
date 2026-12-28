import AdS5CFT4.Protected.GauginoThreeFormCovariance
/-! Identify the covariant alternating triple with the exact increasing
basis tensors used by the chiral frame and selected G3 source. This
removes the last possible representation-convention gap at this
finite-dimensional level. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeForm
open AdS5CFT4.Protected.KK.InternalTwo AdS5CFT4.SUSY.Scalar
open Matrix Finset
open scoped Matrix
def gRaw(i j k:Axis):GMat:=gPack i*(gPack j)ᴴ*gPack k
lemma raw_read(i j k:Axis)(a b:Fin 4):GaussianInt.toComplex (gRaw i j k a b)=raw (realAxis i) (realAxis j) (realAxis k) a b:=by
 unfold gRaw raw
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,map_mul,gPack_read,GaussianInt.toComplex_star,Complex.star_def]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma axis_GI:∀i j k:Axis,i≠j→j≠k→i≠k→
 gRaw j i k= -gRaw i j k ∧ gRaw j k i=gRaw i j k ∧
 gRaw k j i= -gRaw i j k ∧ gRaw k i j=gRaw i j k ∧ gRaw i k j= -gRaw i j k:=by decide +kernel
lemma axis_truth(i j k:Axis)(hij:i≠j)(hjk:j≠k)(hik:i≠k):
 raw (realAxis j) (realAxis i) (realAxis k)= -raw (realAxis i) (realAxis j) (realAxis k) ∧
 raw (realAxis j) (realAxis k) (realAxis i)=raw (realAxis i) (realAxis j) (realAxis k) ∧
 raw (realAxis k) (realAxis j) (realAxis i)= -raw (realAxis i) (realAxis j) (realAxis k) ∧
 raw (realAxis k) (realAxis i) (realAxis j)=raw (realAxis i) (realAxis j) (realAxis k) ∧
 raw (realAxis i) (realAxis k) (realAxis j)= -raw (realAxis i) (realAxis j) (realAxis k):=by
 obtain ⟨a,b,c,d,e⟩:=axis_GI i j k hij hjk hik
 refine ⟨?_,?_,?_,?_,?_⟩ <;>ext u v
 · simpa [raw_read,map_neg,Matrix.neg_apply] using congrArg GaussianInt.toComplex (congrFun (congrFun a u) v)
 · simpa [raw_read] using congrArg GaussianInt.toComplex (congrFun (congrFun b u) v)
 · simpa [raw_read,map_neg,Matrix.neg_apply] using congrArg GaussianInt.toComplex (congrFun (congrFun c u) v)
 · simpa [raw_read] using congrArg GaussianInt.toComplex (congrFun (congrFun d u) v)
 · simpa [raw_read,map_neg,Matrix.neg_apply] using congrArg GaussianInt.toComplex (congrFun (congrFun e u) v)
set_option maxRecDepth 6000 in
lemma three_distinct:∀I:Slot,I.card=3→ix I 0≠ix I 1 ∧ ix I 1≠ix I 2 ∧ ix I 0≠ix I 2:=by decide +kernel
theorem covariant_basis_equals_original(I:Slot)(h:I.card=3):
 chiral (realAxis (ix I 0)) (realAxis (ix I 1)) (realAxis (ix I 2))=triple I:=by
 obtain ⟨a,b,c⟩:=three_distinct I h
 obtain ⟨T₁,T₂,T₃,T₄,T₅⟩:=axis_truth _ _ _ a b c
 unfold chiral
 rw [T₁,T₂,T₃,T₄,T₅]
 change _=raw (realAxis (ix I 0)) (realAxis (ix I 1)) (realAxis (ix I 2))
 ext i j
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring
end AdS5CFT4.Protected.Gaugino.ThreeForm
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.covariant_basis_equals_original
