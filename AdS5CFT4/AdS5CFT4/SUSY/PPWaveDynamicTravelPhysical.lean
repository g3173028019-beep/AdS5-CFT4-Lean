import AdS5CFT4.SUSY.PPWaveDynamicTravelAlgebra
import AdS5CFT4.SUSY.PPWaveDynamicRow
/-! One actual nonzero traveling pair with all eight transverse
directions per sign. The sixteen reusable oscillator labels
are exactly two disjoint sets. The original source mode charge
reads the real γ row for the first sector and γΠ row for the
second; the latter comes with source i phase. Physical level
matching Eq.(2.36) makes H+P=H on this true subspace. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
open PestunLocal (I8)
set_option backward.isDefEq.respectTransparency true
def leftLabel(i:I8):Color 4:= ![(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)] i
def rightLabel(i:I8):Color 4:= ![(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(3,2),(3,3)] i
lemma leftLabel_inj:Function.Injective leftLabel:=by
 intro a b H;fin_cases a <;>fin_cases b<;>simp [leftLabel] at H ⊢
lemma rightLabel_inj:Function.Injective rightLabel:=by
 intro a b H;fin_cases a <;>fin_cases b<;>simp [rightLabel] at H ⊢
lemma inequivalent(i j:I8):leftLabel i≠rightLabel j:=by fin_cases i<;>fin_cases j<;>decide
def leftSet:Finset (Color 4):=Finset.univ.image leftLabel
def rightSet:Finset (Color 4):=Finset.univ.image rightLabel
lemma left_eight:leftSet.card=8:=by
 rw [leftSet,Finset.card_image_of_injective _ leftLabel_inj,Finset.card_univ,Fintype.card_fin]
lemma right_eight:rightSet.card=8:=by
 rw [rightSet,Finset.card_image_of_injective _ rightLabel_inj,Finset.card_univ,Fintype.card_fin]
lemma disjoint_labels:Disjoint leftSet rightSet:=by
 apply Finset.disjoint_left.2
 intro q h j
 obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h
 obtain ⟨b,_,E⟩:=Finset.mem_image.mp j
 exact inequivalent a b E.symm
def origAnnL(α:I8):I8→Op 4:=act (Rrow α)ᵀ (fun i=>FA (leftLabel i))
def origCreL(α:I8):I8→Op 4:=act (Rrow α)ᵀ (fun i=>FC (leftLabel i))
def origAnnR(α:I8):I8→Op 4:=act (Rrow α*PiCh)ᵀ (fun i=>FA (rightLabel i))
def origCreR(α:I8):I8→Op 4:=act (Rrow α*PiCh)ᵀ (fun i=>FC (rightLabel i))
lemma readAL(α:I8):act (Rrow α) (origAnnL α)=fun i=>FA (leftLabel i):=by
 rw [origAnnL,←act_mul,Rrow_ortho,act_one]
lemma readCL(α:I8):act (Rrow α) (origCreL α)=fun i=>FC (leftLabel i):=by
 rw [origCreL,←act_mul,Rrow_ortho,act_one]
lemma readAR(α:I8):act (Rrow α) (act PiCh (origAnnR α))=fun i=>FA (rightLabel i):=by
 rw [origAnnR,←act_mul,←act_mul,RPi_ortho,act_one]
lemma readCR(α:I8):act (Rrow α) (act PiCh (origCreR α))=fun i=>FC (rightLabel i):=by
 rw [origCreR,←act_mul,←act_mul,RPi_ortho,act_one]
def originalTravelQ(α:I8)(m k:ℝ):Op 4:=
 ((leftAmp m k:ℝ):ℂ) •
   (∑i:I8,(BC (leftLabel i)*act (Rrow α) (origAnnL α) i+
              act (Rrow α) (origCreL α) i*BA (leftLabel i)))+
 (Complex.I*((rightAmp m k:ℝ):ℂ)) •
   (∑i:I8,(BC (rightLabel i)*act (Rrow α) (act PiCh (origAnnR α)) i-
              act (Rrow α) (act PiCh (origCreR α)) i*BA (rightLabel i)))
theorem originalTravel_eq(α:I8)(m k:ℝ):originalTravelQ α m k=travelQ leftSet rightSet m k:=by
 unfold originalTravelQ travelQ plusCharge realCharge
 rw [readAL,readCL,readAR,readCR]
 simp only [Ssel,Tsel,sTerm,tTerm,leftSet,rightSet,Finset.sum_image leftLabel_inj.injOn,
    Finset.sum_image rightLabel_inj.injOn,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 apply LinearMap.ext;intro v
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,Finset.sum_sub_distrib]
lemma rotate_bilinear4(A:M8)(u v:I8→Op 4):
 (∑a:I8,act Aᵀ u a*v a)=∑i:I8,u i*act A v i:=by
 simp only [act,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
 rw [Finset.sum_comm]
def originalLeftNumber(α:I8):Op 4:=
 ∑i:I8,(BC (leftLabel i)*BA (leftLabel i)+origCreL α i*origAnnL α i)
def originalRightNumber(α:I8):Op 4:=
 ∑i:I8,(BC (rightLabel i)*BA (rightLabel i)+origCreR α i*origAnnR α i)
lemma original_left_number(α:I8):originalLeftNumber α=occSel leftSet:=by
 unfold originalLeftNumber origCreL origAnnL
 rw [Finset.sum_add_distrib,rotate_bilinear4,←act_mul,Rrow_ortho,act_one]
 simp only [occSel,leftSet,Finset.sum_image leftLabel_inj.injOn,occTerm,Finset.sum_add_distrib]
lemma original_right_number(α:I8):originalRightNumber α=occSel rightSet:=by
 unfold originalRightNumber origCreR origAnnR
 rw [Finset.sum_add_distrib,rotate_bilinear4,←act_mul,RPi_ortho,act_one]
 simp only [occSel,rightSet,Finset.sum_image rightLabel_inj.injOn,occTerm,Finset.sum_add_distrib]
def originalTravelH(α:I8)(m k:ℝ):Op 4:=
 (wFreq m k:ℂ) • (originalLeftNumber α+originalRightNumber α)
def originalTravelP(α:I8)(k:ℝ):Op 4:=
 (k:ℂ) • (originalLeftNumber α-originalRightNumber α)
lemma originalH_read(α:I8)(m k:ℝ):originalTravelH α m k=travelH leftSet rightSet m k:=by
 rw [originalTravelH,original_left_number,original_right_number,travelH]
lemma originalP_read(α:I8)(k:ℝ):originalTravelP α k=travelP leftSet rightSet k:=by
 rw [originalTravelP,original_left_number,original_right_number,travelP]
theorem actual_traveling_pair(α:I8){m:ℝ}(hm:0<m)(k:ℝ):
 originalTravelQ α m k*originalTravelQ α m k=
 travelH leftSet rightSet m k+travelP leftSet rightSet k:=by
 rw [originalTravel_eq]
 exact travel_actual_square _ _ disjoint_labels hm k
theorem actual_closed_string_pair(α:I8){m:ℝ}(hm:0<m)(k:ℝ)(v:Mix 4)
 (h:travelP leftSet rightSet k v=0):
 originalTravelQ α m k (originalTravelQ α m k v)=travelH leftSet rightSet m k v:=by
 rw [originalTravel_eq]
 exact physical_level_match _ _ disjoint_labels hm k v h
theorem original_source_pair_square(α:I8){m:ℝ}(hm:0<m)(k:ℝ):
 originalTravelQ α m k*originalTravelQ α m k=
 originalTravelH α m k+originalTravelP α k:=by
 rw [originalH_read,originalP_read]
 exact actual_traveling_pair α hm k
theorem original_source_physical(α:I8){m:ℝ}(hm:0<m)(k:ℝ)(v:Mix 4)
 (h:originalTravelP α k v=0):
 originalTravelQ α m k (originalTravelQ α m k v)=originalTravelH α m k v:=by
 rw [originalH_read]
 rw [originalP_read] at h
 exact actual_closed_string_pair α hm k v h
lemma source_plus_adjoint{N:ℕ}(s:Finset (Color N))(t:ℝ):
 Adj (plusCharge s t) (plusCharge s t):=by
 have E:Adj (Ssel s) (Tsel s):=by
  unfold Ssel Tsel;apply Adj_sum;intro i _;exact st_adj i
 have H:=Adj_add E (Adj_symm E)
 intro u v
 simp only [plusCharge,LinearMap.smul_apply,gram_smul_left,gram_smul_right,H u v]
 simp [gram_add_right,add_comm]
theorem original_source_selfadjoint(α:I8)(m k:ℝ):Adj (originalTravelQ α m k) (originalTravelQ α m k):=by
 rw [originalTravel_eq,travelQ]
 exact Adj_add (source_plus_adjoint _ _) (charge_selfadjoint _ _)
#print axioms disjoint_labels
#print axioms originalTravel_eq
#print axioms actual_traveling_pair
#print axioms actual_closed_string_pair
#print axioms original_source_pair_square
#print axioms original_source_physical
#print axioms original_source_selfadjoint
end AdS5CFT4.SUSY.PPWaveDynamical
