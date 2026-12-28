import AdS5CFT4.SUSY.ShortRecombineJointNorm

/-! Actual fermionic order signs of the independent extremal
recombination operations. D contains one Q and one even J_-
factor, B contains two Qs. The relative D-D order is odd, not
classical commuting labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open SharedGrading
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)(T:Rep (!side) V)
variable (E:JointLaw R T)
include E
lemma cross_QL(i:Fin 2)(v:V):Q T i (L R v)=L R (Q T i v):=by
 simpa [Q,L,mat] using cross_comm R T E .L (.Q i) rfl v
lemma cross_LQ(i:Fin 2)(v:V):L T (Q R i v)=Q R i (L T v):=by
 simpa [L,mat] using cross_evenQ R T E .L rfl i v
lemma cross_LL(v:V):L T (L R v)=L R (L T v):=by
 simpa [L,mat] using cross_evenL R T E .L v

lemma otherQ_low(i:Fin 2)(v:V)(j:ℝ):
 Q T i (lowDesc R v j)= -lowDesc R (Q T i v) j:=by
 unfold lowDesc
 rw [map_sub,map_smul,cross_QQ R T E i 1,cross_QQ R T E i 0,cross_QL R T E,smul_neg]
 abel
lemma otherL_low(v:V)(j:ℝ):
 L T (lowDesc R v j)=lowDesc R (L T v) j:=by
 unfold lowDesc
 rw [map_sub,map_smul,cross_LQ R T E 1,cross_LQ R T E 0,cross_LL R T E]
lemma otherQ_second(i:Fin 2)(v:V):
 Q T i (secondDesc R v)=secondDesc R (Q T i v):=by
 unfold secondDesc
 rw [cross_QQ R T E i 0,cross_QQ R T E i 1,map_neg,neg_neg]
lemma otherL_second(v:V):
 L T (secondDesc R v)=secondDesc R (L T v):=by
 unfold secondDesc
 rw [cross_LQ R T E,cross_LQ R T E]

omit E
lemma lowDesc_sub(v w:V)(j:ℝ):lowDesc R (v-w) j=lowDesc R v j-lowDesc R w j:=by
 unfold lowDesc
 simp only [map_sub,smul_sub]
 abel
lemma lowDesc_smul(c:ℂ)(v:V)(j:ℝ):lowDesc R (c • v) j=c • lowDesc R v j:=by
 unfold lowDesc
 simp only [map_smul,smul_sub]
 module
lemma lowDesc_neg(v:V)(j:ℝ):lowDesc R (-v) j= -lowDesc R v j:=by
 unfold lowDesc
 simp only [map_neg,smul_neg]
 abel
lemma secondDesc_sub(v w:V):secondDesc R (v-w)=secondDesc R v-secondDesc R w:=by
 simp [secondDesc,map_sub]
lemma secondDesc_smul(c:ℂ)(v:V):secondDesc R (c • v)=c • secondDesc R v:=by
 simp [secondDesc,map_smul]

include E
theorem double_low_order(v:V)(j l:ℝ):
 lowDesc T (lowDesc R v j) l= -lowDesc R (lowDesc T v l) j:=by
 change (((2*l:ℝ):ℂ) • Q T 1 (lowDesc R v j)-
  Q T 0 (L T (lowDesc R v j)))=
  -lowDesc R (((2*l:ℝ):ℂ) • Q T 1 v-Q T 0 (L T v)) j
 rw [otherQ_low R T E,otherL_low R T E,otherQ_low R T E,
   lowDesc_sub,lowDesc_smul,smul_neg]
 abel
theorem double_second_order(v:V):
 secondDesc T (secondDesc R v)=secondDesc R (secondDesc T v):=by
 change Q T 0 (Q T 1 (secondDesc R v))=secondDesc R (secondDesc T v)
 rw [otherQ_second R T E,otherQ_second R T E]
 rfl
theorem low_second_order(v:V)(j:ℝ):
 lowDesc T (secondDesc R v) j=secondDesc R (lowDesc T v j):=by
 change (((2*j:ℝ):ℂ) • Q T 1 (secondDesc R v)-
  Q T 0 (L T (secondDesc R v)))=
  secondDesc R (((2*j:ℝ):ℂ) • Q T 1 v-Q T 0 (L T v))
 rw [otherQ_second R T E,otherL_second R T E,otherQ_second R T E,
   secondDesc_sub,secondDesc_smul]
theorem second_low_order(v:V)(j:ℝ):
 secondDesc T (lowDesc R v j)=lowDesc R (secondDesc T v) j:=by
 change Q T 0 (Q T 1 (lowDesc R v j))=lowDesc R (secondDesc T v) j
 rw [otherQ_low R T E,map_neg,otherQ_low R T E,neg_neg]
 rfl

omit E
/-- Flip the two restrictions of the same action with the
graded signs, retaining the true matrix cross law. -/
theorem jointLaw_flip{A:Rep false V}{B:Rep true V}(M:JointLaw A B):JointLaw B A:=by
 refine ⟨M.common.symm,?_⟩
 intro a b
 rw [cross_corner,map_zero]
 have H:=M.cross b a
 rw [cross_corner,map_zero,M.common] at H
 cases ha:grade a <;>cases hb:grade b <;>
 simp only [superBracket,ha,hb,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true] at H ⊢
 · exact (sub_eq_zero.mpr (sub_eq_zero.mp H.symm).symm).symm
 · exact (sub_eq_zero.mpr (sub_eq_zero.mp H.symm).symm).symm
 · exact (sub_eq_zero.mpr (sub_eq_zero.mp H.symm).symm).symm
 · rw [add_comm];exact H

#print axioms double_low_order
#print axioms double_second_order
#print axioms low_second_order
#print axioms second_low_order
#print axioms jointLaw_flip
end AdS5CFT4.SUSY.Super.Gap
