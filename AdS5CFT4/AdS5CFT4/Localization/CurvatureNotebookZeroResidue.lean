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
lemma zero_cert0:moment zero.c0=[]:=by decide +kernel
theorem zero_res0(f P:ℂ):(∫p,eval f P p zero.c0 ∂circle2)=0:=by
  rw [actual_constant_coefficient,zero_cert0]
  simp [eval,monEval,char_zero]
  <;>ring
lemma zero_cert1:moment zero.c1=[]:=by decide +kernel
theorem zero_res1(f P:ℂ):(∫p,eval f P p zero.c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,zero_cert1]
  simp [eval,monEval,char_zero]
  <;>ring
lemma zero_cert2:moment (zero*d).c1=[]:=by decide +kernel
theorem zero_res2(f P:ℂ):(∫p,eval f P p (zero*d).c1 ∂circle2)=0:=by
  rw [actual_constant_coefficient,zero_cert2]
  simp [eval,monEval,char_zero]
  <;>ring
lemma zero_cert3:moment zero.c2=[⟨8,2,0,0,0⟩,⟨-8,2,0,0,0⟩]:=by decide +kernel
theorem zero_res3(f P:ℂ):(∫p,eval f P p zero.c2 ∂circle2)=0:=by
  rw [actual_constant_coefficient,zero_cert3]
  simp [eval,monEval,char_zero]
  <;>ring
lemma zero_cert4:moment (zero*d).c2=[⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-4,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨-8,1,0,0,0⟩]:=by decide +kernel
theorem zero_res4(f P:ℂ):(∫p,eval f P p (zero*d).c2 ∂circle2)=-4*f:=by
  rw [actual_constant_coefficient,zero_cert4]
  simp [eval,monEval,char_zero]
  <;>ring
lemma zero_cert5:moment (zero*d*d).c2=[⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩]:=by decide +kernel
theorem zero_res5(f P:ℂ):(∫p,eval f P p (zero*d*d).c2 ∂circle2)=4:=by
  rw [actual_constant_coefficient,zero_cert5]
  simp [eval,monEval,char_zero]
  <;>ring
#print axioms zero_res4
#print axioms zero_res5
end AdS5CFT4.Localization.CurvatureNotebook
