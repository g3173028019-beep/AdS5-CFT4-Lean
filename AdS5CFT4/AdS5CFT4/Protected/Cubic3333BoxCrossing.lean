import AdS5CFT4.Protected.Cubic3333KonishiOPE
/-! Weight-three one-loop addition in the original measured
Euclidean Feynman parameters. The direct short-distance source
is literally the section of that same box. Box crossing itself
was proved by SUSY.BoxExternalLegs; its large historical closure
is not recompiled here. The new full color/R crossing
compatibility uses those relations as explicit hypotheses. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Real MeasureTheory
open AdS5CFT4.Protected.KonishiBox
open AdS5CFT4.Localization.BoxParameter
open AdS5CFT4.Localization.BoxAngular AdS5CFT4.Localization.BoxRadial

def measuredBox(U V:ℝ):ℝ:=∫t,(-log U-2*log t)/(1+(V-1-U)*t+U*t^2) ∂μ
def originalLoop3(N:ℕ)(U V A B C:ℝ):ℝ:=
 realLoopScale N*measuredBox U V*wardProp U V A B C*(A+B+C)

lemma ward_swap(U V A B C:ℝ):wardProp V U C B A=wardProp U V A B C:=by
 unfold wardProp
 ring

lemma ward_invert(U V A B C:ℝ)(hV:V≠0):
 wardProp (U/V) V⁻¹ A C B=V⁻¹*wardProp U V A B C:=by
 unfold wardProp
 field_simp
 ring

theorem actual_loop_cross_swap(N:ℕ)(U V A B C:ℝ)(boxCov:measuredBox U V=measuredBox V U):
 originalLoop3 N U V A B C=originalLoop3 N V U C B A:=by
 unfold originalLoop3
 rw [←boxCov,ward_swap]
 ring

theorem actual_loop_cross_invert(N:ℕ)(U V A B C:ℝ)(hV:V≠0)
 (boxCov:measuredBox (U/V) V⁻¹=V*measuredBox U V):
 originalLoop3 N U V A B C=originalLoop3 N (U/V) V⁻¹ A C B:=by
 unfold originalLoop3
 rw [boxCov,ward_invert U V A B C hV]
 field_simp
 ring

lemma direct_actual_box{u:ℝ}(hu:0<u)(h1:u<1):measuredBox u 1=sectionBox u:=by
 rw [original_box hu h1]
 unfold measuredBox kernel numerator den
 apply integral_congr_ae
 filter_upwards with t
 congr 1
 ring

theorem true_direct_section(N:ℕ){u:ℝ}(hu:0<u)(h1:u<1)(S T:ℝ):
 originalLoop3 N u 1 1 (u*S) (u*T)=u*source3 N S T u:=by
 have E:=actual_ward_binding u 1 S T (by norm_num: (1:ℝ)≠0)
 simp only [div_one] at E
 unfold originalLoop3 source3 wardThree
 rw [direct_actual_box hu h1,E]
 ring

#print axioms actual_loop_cross_swap
#print axioms actual_loop_cross_invert
#print axioms true_direct_section
end AdS5CFT4.Protected.CubicColor
