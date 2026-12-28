import AdS5CFT4.Protected.TwoFormBoundaryPolarization
/-! Nonvanishing selected cross-pair for the actual Lorentz boundary
Hodge projectors. The sample polarization is the same nonzero one
used in the original radial KK eigenmodes. The +/− Hermitian wedge
cross pairing is i/2, so multiplying by −i gives the positive 1/2
normalization on this selected conjugate source pair. This verifies
nondegeneracy locally in the physical boundary variation algebra;
it is not a full renormalized-action prediction. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization
open Finset Complex
open scoped BigOperators ComplexConjugate
def sampleSlot:BSlot:=⟨{0,1},sample_boundary⟩
lemma sample_other_slot:(other sampleSlot).1=({2,3}:Slot):=by decide +kernel
lemma signed_sample:wedgeSign sampleSlot=1:=by decide +kernel
lemma sample_pair_read(w:Coeff):wedgePair sample w=w (other sampleSlot).1:=by
 unfold wedgePair
 rw [sum_eq_single sampleSlot]
 · rw [signed_sample];change (1:ℂ)*sample ({0,1}:Slot)*w (other sampleSlot).1=_
   simp [sample]
 · intro I _ N
   have H:I.1≠({0,1}:Slot):=by intro E;apply N;exact Subtype.ext E
   simp [sample,H]
 · simp
lemma wedge_sample_zero:wedgePair sample sample=0:=by
 rw [sample_pair_read,sample_other_slot]
 have H:({2,3}:Slot)≠{0,1}:=by decide
 simp [sample,H]
lemma star_sample_value:boundaryStar sample ({2,3}:Slot)= -1:=by
 have S:signA ({2,3}:Slot)ᶜ= -1:=by decide +kernel
 have E:boundaryOther ({2,3}:Slot)=({0,1}:Slot):=by decide +kernel
 unfold boundaryStar;rw [S,E];simp [sample]
lemma wedge_sample_star:wedgePair sample (boundaryStar sample)= -1:=by rw [sample_pair_read,sample_other_slot,star_sample_value]
lemma wedge_star_star:wedgePair (boundaryStar sample) (boundaryStar sample)=0:=by
 rw [original_star_adjoint]
 have H:wedgePair sample (boundaryStar (boundaryStar sample))=wedgePair sample (fun I=> -sample I):=
   pair_congr_right _ _ _ (fun I=>boundary_square sample I.1 I.2)
 rw [H]
 have P:=pair_right_scale sample sample (-1)
 simpa only [neg_one_mul,wedge_sample_zero,neg_zero] using P
lemma sample_conj_plus(I:Slot):conj (chirPlus sample I)=chirMinus sample I:=by
 unfold chirPlus chirMinus boundaryStar sample
 split_ifs <;>norm_num [map_ofNat,Complex.conj_I] <;>ring
theorem opposite_sample_pair:hermitianWedge (chirPlus sample) (chirMinus sample)=Complex.I/2:=by
 unfold hermitianWedge
 rw [show (fun I=>conj (chirPlus sample I))=chirMinus sample from funext sample_conj_plus]
 have S:chirMinus sample=fun I=>(1/2:ℂ)*(sample I+(-Complex.I)*boundaryStar sample I):=by
   funext I;unfold chirMinus;ring
 rw [S,pair_left_scale,pair_right_scale,pair_left_add,pair_right_add,pair_right_add]
 simp_rw [pair_left_scale,pair_right_scale]
 rw [original_star_adjoint sample sample,wedge_sample_zero,wedge_sample_star,wedge_star_star]
 ring
theorem positive_selected_boundary_pair:
 -Complex.I*hermitianWedge (chirPlus sample) (chirMinus sample)=(1:ℂ)/2:=by
 rw [opposite_sample_pair]
 linear_combination -(1/2:ℂ)*Complex.I_mul_I
end AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization
#print axioms AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization.positive_selected_boundary_pair
