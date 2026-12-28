import AdS5CFT4.Localization.CurvatureNotebookJet
/-! Exact rational certificate of the source Laurent coefficient;
each list equality is actual kernel reduction, followed by the
measured character-average theorem. The polynomial coefficients
are symbolic in φ and π² throughout. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
lemma minus_cert0:moment minus.c0=[]:=by decide +kernel
theorem minus_res0(f P:ℂ):(∫p,eval f P p minus.c0 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert0]
  simp [eval,monEval,char_zero]
  <;>ring
lemma minus_cert1:moment minus.c1=[]:=by decide +kernel
theorem minus_res1(f P:ℂ):(∫p,eval f P p minus.c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert1]
  simp [eval,monEval,char_zero]
  <;>ring
lemma minus_cert2:moment (minus*d).c1=[]:=by decide +kernel
theorem minus_res2(f P:ℂ):(∫p,eval f P p (minus*d).c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert2]
  simp [eval,monEval,char_zero]
  <;>ring
lemma minus_cert3:moment minus.c2=[]:=by decide +kernel
theorem minus_res3(f P:ℂ):(∫p,eval f P p minus.c2 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert3]
  simp [eval,monEval,char_zero]
  <;>ring
lemma minus_cert4:moment (minus*d).c2=[⟨-2,1,0,0,0⟩,⟨2,1,0,0,0⟩]:=by decide +kernel
theorem minus_res4(f P:ℂ):(∫p,eval f P p (minus*d).c2 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert4]
  simp [eval,monEval,char_zero]
  <;>ring
lemma minus_cert5:moment (minus*d*d).c2=[]:=by decide +kernel
theorem minus_res5(f P:ℂ):(∫p,eval f P p (minus*d*d).c2 ∂circle2)=0:=by
  rw [actual_constant_coefficient,minus_cert5]
  simp [eval,monEval,char_zero]
  <;>ring
#print axioms minus_res4
#print axioms minus_res5
end AdS5CFT4.Localization.CurvatureNotebook
