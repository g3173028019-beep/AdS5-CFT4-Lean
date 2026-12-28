import AdS5CFT4.Protected.TwoFormBoundaryAxisResponse
/-! Exact source and response polarizations in the declared Wick
convention, not only coincident Hodge eigenvalues. The same
nonzero Lorentz radial sample maps onto the physical Euclidean
pair (t_E,x₁)±(x₂,x₃), with its normalization and phase fixed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Wick
open Complex Finset
open AdS5CFT4.Protected.KK.InternalTwo (GI gi gint map_gint map_gi)
open scoped ComplexConjugate
def sampleGI(I:Slot):GI:=if I={0,1} then 1 else 0
def sampleStarGI(I:Slot):GI:=gint (signA Iᶜ)*sampleGI (boundaryOther I)
def plusGI(I:Slot):GI:=sampleGI I+gi*sampleStarGI I
def minusGI(I:Slot):GI:=sampleGI I-gi*sampleStarGI I
def ePlus(E:Slot):ℂ:=if E={1,2} ∨ E={3,4} then 1 else 0
def eMinus(E:Slot):ℂ:=if E={1,2} then 1 else if E={3,4} then -1 else 0
lemma sampleGI_map(I:Slot):GaussianInt.toComplex (sampleGI I)=sample I:=by unfold sampleGI sample;split_ifs <;>simp
lemma starGI_map(I:Slot):GaussianInt.toComplex (sampleStarGI I)=boundaryStar sample I:=by
 unfold sampleStarGI boundaryStar
 rw [map_mul,map_gint,sampleGI_map]
lemma plusGI_map(I:Slot):GaussianInt.toComplex (plusGI I)=2*chirPlus sample I:=by
 unfold plusGI chirPlus
 rw [map_add,map_mul,map_gi,sampleGI_map,starGI_map];ring
lemma minusGI_map(I:Slot):GaussianInt.toComplex (minusGI I)=2*chirMinus sample I:=by
 unfold minusGI chirMinus
 rw [map_sub,map_mul,map_gi,sampleGI_map,starGI_map];ring
set_option maxRecDepth 6000 in
lemma plus_exact_gi:∀E:Slot,eBoundary E→wickWeightGI E*plusGI (lorSlot E)= -(gi*(if E={1,2}∨E={3,4} then 1 else 0)):=by decide +kernel
set_option maxRecDepth 6000 in
lemma minus_exact_gi:∀E:Slot,eBoundary E→wickWeightGI E*minusGI (lorSlot E)= -(gi*(if E={1,2} then 1 else if E={3,4} then -1 else 0)):=by decide +kernel
theorem actual_wick_sample_plus(E:Slot)(h:eBoundary E):
 pull (chirPlus sample) E=(-Complex.I/2)*ePlus E:=by
 have H:=congrArg GaussianInt.toComplex (plus_exact_gi E h)
 simp only [map_mul,map_neg,map_gi,plusGI_map] at H
 unfold pull wickWeight ePlus
 split_ifs at H ⊢ <;>simp_all <;>linear_combination H/2
theorem actual_wick_sample_minus(E:Slot)(h:eBoundary E):
 pull (chirMinus sample) E=(-Complex.I/2)*eMinus E:=by
 have H:=congrArg GaussianInt.toComplex (minus_exact_gi E h)
 simp only [map_mul,map_neg,map_gi,minusGI_map] at H
 unfold pull wickWeight eMinus
 split_ifs at H ⊢ <;>simp_all <;>linear_combination H/2
end AdS5CFT4.Protected.KK.ThreeForm.Wick
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.actual_wick_sample_plus
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.actual_wick_sample_minus
