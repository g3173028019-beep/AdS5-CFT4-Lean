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
lemma plus_cert0:moment plus.c0=[⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩]:=by decide +kernel
theorem plus_res0(f P:ℂ):(∫p,eval f P p plus.c0 ∂circle2)=0:=by
  rw [actual_constant_coefficient,plus_cert0]
  simp [eval,monEval,char_zero]
  <;>ring
lemma plus_cert1:moment plus.c1=[]:=by decide +kernel
theorem plus_res1(f P:ℂ):(∫p,eval f P p plus.c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,plus_cert1]
  simp [eval,monEval,char_zero]
  <;>ring
lemma plus_cert2:moment (plus*d).c1=[]:=by decide +kernel
theorem plus_res2(f P:ℂ):(∫p,eval f P p (plus*d).c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,plus_cert2]
  simp [eval,monEval,char_zero]
  <;>ring
lemma plus_cert3:moment plus.c2=[⟨-16,2,0,0,0⟩,⟨-16,2,0,0,0⟩,⟨-16,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨-16,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨-8,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨-16,2,0,0,0⟩,⟨-16,2,0,0,0⟩,⟨16,2,0,0,0⟩,⟨8,2,0,0,0⟩]:=by decide +kernel
theorem plus_res3(f P:ℂ):(∫p,eval f P p plus.c2 ∂circle2)=0:=by
  rw [actual_constant_coefficient,plus_cert3]
  simp [eval,monEval,char_zero]
  <;>ring
lemma plus_cert4:moment (plus*d).c2=[⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨-8,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨2,1,0,0,0⟩]:=by decide +kernel
theorem plus_res4(f P:ℂ):(∫p,eval f P p (plus*d).c2 ∂circle2)=-4*f:=by
  rw [actual_constant_coefficient,plus_cert4]
  simp [eval,monEval,char_zero]
  <;>ring
lemma plus_cert5:moment (plus*d*d).c2=[⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩]:=by decide +kernel
theorem plus_res5(f P:ℂ):(∫p,eval f P p (plus*d*d).c2 ∂circle2)=-4:=by
  rw [actual_constant_coefficient,plus_cert5]
  simp [eval,monEval,char_zero]
  <;>ring
#print axioms plus_res4
#print axioms plus_res5
end AdS5CFT4.Localization.CurvatureNotebook
