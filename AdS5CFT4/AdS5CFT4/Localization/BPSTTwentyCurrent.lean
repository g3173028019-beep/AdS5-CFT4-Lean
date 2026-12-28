import AdS5CFT4.Localization.BPSTTwentyFierz
import AdS5CFT4.Localization.BPSTContactBounds
import AdS5CFT4.Protected.FourPointD
/-! # Actual split-flavor one-instanton contribution to selected protected four-point
The four insertions have dimension two, not four. Each bilinear squared
uses four zero modes, not the one mode of a dilatino; two flavors at p₁,p₂
and the complementary two at p₃,p₄ yield the position prefactor. -/
open Matrix Real MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTTwentyCurrent
open AdS5CFT4.Protected.Witten
open BPSTBerezin BPSTConnection BPSTTwentyFierz
abbrev x4:=Fin 4→E4
def point (x:x4) (b:B) (A:Fin 4) : X := fun j ↦
  if A.val<2 then (match b with | .inl _=>x 0 j | .inr _=>x 1 j)
  else (match b with | .inl _=>x 2 j | .inr _=>x 3 j)
def disp (x:x4) (A:Fin 4):X:= if A.val<2 then BPSTDictionary.q (x 0) (x 1) else BPSTDictionary.q (x 2) (x 3)
def soak (z:ℝ) (a:E4) (x:x4) : ℂ := insert z (fun j ↦a j) (fun j ↦point x j.1 j.2) (fun _=>1)
def pre (x:x4) := dist (x 0) (x 1)^4*dist (x 2) (x 3)^4
theorem saturation {z:ℝ} (h:0<z) (a:E4) (x:x4) : soak z a x=(pre x:ℂ) := by
  have E (A:Fin 4) (i:Fin 2):upper (fun j ↦point x j.1 j.2) A i-lower (fun j ↦point x j.1 j.2) A i=disp x A := by
    ext j;by_cases P:A.val<2 <;>simp [upper,lower,point,disp,P,BPSTDictionary.q,PiLp.sub_apply]
  rw [soak,genuine_nonzero_shape h _ _ _ E]
  norm_num [Fin.prod_univ_four,disp,BPSTDictionary.distance,pre];push_cast;ring
/-- Remove the constant local color/spin convention from the value obtained
by squaring the actual second-order SUSY scalar profile. -/
def source (z:ℝ) (a p:E4):ℂ:=bilinearSquared z (BPSTDictionary.q a p)/(-384)
theorem source_shape {z:ℝ} (h:0<z) (a p:E4) : source z a p=(Contact.Kraw 4 z a p:ℂ) := by
  unfold source;rw [local_value h];unfold D;rw [BPSTDictionary.distance,Contact.Kraw]
  norm_num [Real.rpow_ofNat,div_pow] <;>push_cast <;>ring
def insertion (x:x4) (P:Contact.Point 4):ℂ := (P.1^5:ℝ)⁻¹ • (soak P.1 P.2 x *∏i:Fin 4,source P.1 P.2 (x i))
theorem pointwise (x:x4) (P:Contact.Point 4) (h:0<P.1) :
    insertion x P=(pre x:ℂ)*(Contact.Four.density 4 (x 0) (x 1) (x 2) (x 3) P:ℂ) := by
  unfold insertion Contact.Four.density;simp_rw [saturation h,source_shape h,Fin.prod_univ_four]
  rw [Real.rpow_neg h.le,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
  rw [Complex.real_smul];push_cast;ring
def original (x:x4) := ∫P:Contact.Point 4,insertion x P ∂(Contact.halfSpace 4)
theorem four (x:x4) : original x=(pre x:ℂ)*(Contact.Four.D 4 (x 0) (x 1) (x 2) (x 3):ℂ) := by
  have H : ∀ᵐ P:Contact.Point 4 ∂(Contact.halfSpace 4),0<P.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  unfold original;rw [integral_congr_ae (H.mono (fun P h ↦pointwise x P h)),integral_const_mul,integral_complex_ofReal]
  rfl
theorem measured_l1 {x:x4} (sep:Contact.Four.separated (x 0) (x 1) (x 2) (x 3)) :
    Integrable (insertion x) (Contact.halfSpace 4) := by
  have H : ∀ᵐ P:Contact.Point 4 ∂(Contact.halfSpace 4),0<P.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  exact (((Contact.Four.integrable_four (by norm_num : (1:ℝ)<4) sep).ofReal).const_mul (pre x:ℂ)).congr
    (H.mono (fun P h ↦(pointwise x P h).symm))
#print axioms saturation
#print axioms four
#print axioms measured_l1
end AdS5CFT4.Localization.BPSTTwentyCurrent

