import AdS5CFT4.Localization.BPSTTwentyMellin
/-! The same SU(2) one-instanton Q+Q+Q-Q- source has different
leading twists in the charged 12|34 and neutral 13|24 OPEs.
The external physical dimensions are two, even though the true
ordinary D-function has four auxiliary weight-four legs.
Keep the original stripped scalar and instanton constants stripped. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real MeasureTheory
open AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Localization.BPSTTwentyCurrent

def neutral(u v:ℝ):ℝ:=u^2*contactProfile 4 u v
def charged(u v:ℝ):ℝ:=u^4*contactProfile 4 u v

lemma middle_swap(d:ℝ)(x y w v:E4):D d x y w v=D d x w y v:=by
 unfold D
 apply integral_congr_ae
 filter_upwards with P
 unfold density
 ring

theorem charged_position {x:x4}(h:separated (x 0) (x 1) (x 2) (x 3)):
 original x=(((dist (x 0) (x 1)*dist (x 2) (x 3))^4)⁻¹*
   charged (U (x 0) (x 1) (x 2) (x 3)) (V (x 0) (x 1) (x 2) (x 3)):ℝ):=by
 rw [AdS5CFT4.Localization.BPSTTwentyMellin.position h]
 apply congrArg (fun r:ℝ=>(r:ℂ))
 unfold AdS5CFT4.Localization.BPSTTwentyMellin.reduced charged
 obtain ⟨a,b,c,d,e,f⟩:=h
 unfold U
 field_simp [(dist_pos.mpr a).ne',(dist_pos.mpr b).ne',(dist_pos.mpr e).ne',(dist_pos.mpr f).ne']
 <;>ring

theorem neutral_position {x:x4}(h:separated (x 0) (x 1) (x 2) (x 3)):
 original x=(((dist (x 0) (x 2)*dist (x 1) (x 3))^4)⁻¹*
   neutral (U (x 0) (x 2) (x 1) (x 3)) (V (x 0) (x 2) (x 1) (x 3)):ℝ):=by
 obtain ⟨a,b,c,d,e,f⟩:=h
 have H:separated (x 0) (x 2) (x 1) (x 3):=⟨b,a,c,d.symm,f,e⟩
 rw [four,middle_swap 4,physical_contact (by norm_num : (1:ℝ)<4) H,←Complex.ofReal_mul]
 apply congrArg (fun r:ℝ=>(r:ℂ))
 unfold pre neutral U
 norm_num [Real.rpow_ofNat]
 field_simp [(dist_pos.mpr a).ne',(dist_pos.mpr b).ne',(dist_pos.mpr e).ne',(dist_pos.mpr f).ne']
 <;>ring

#print axioms charged_position
#print axioms neutral_position
end AdS5CFT4.Protected.InstantonTwentyOPE
