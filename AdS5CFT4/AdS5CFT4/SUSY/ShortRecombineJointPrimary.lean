import AdS5CFT4.SUSY.ShortRecombineJointMatrix

/-! Preserve one actual radial corner primary under the other
corner's prospective null-state operation. Both representations
are restrictions of the very same linear action. The mixed laws
are the true disjoint-support matrix brackets just proved. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open SharedGrading
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)(T:Rep (!side) V)

structure JointLaw:Prop where
 common:R.op=T.op
 cross:∀a b:Gen,R.op (superBracket (grade a) (grade b) (mat side a) (mat (!side) b))=
   superBracket (grade a) (grade b) (R.op (mat side a)) (R.op (mat (!side) b))

variable (E:JointLaw R T)
include E

lemma cross_comm(a b:Gen)(h:(grade a && grade b)=false)(w:V):
 T.op (mat (!side) b) (R.op (mat side a) w)=
 R.op (mat side a) (T.op (mat (!side) b) w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.cross a b)
 rw [cross_corner,map_zero,LinearMap.zero_apply] at H
 rw [E.common] at H
 have F:=sub_eq_zero.mp (by simpa [superBracket,h,Module.End.mul_apply] using H.symm :
   T.op (mat side a) (T.op (mat (!side) b) w)-T.op (mat (!side) b) (T.op (mat side a) w)=0)
 rw [E.common];exact F.symm

lemma cross_anti(a b:Gen)(h:(grade a && grade b)=true)(w:V):
 T.op (mat (!side) b) (R.op (mat side a) w)+
 R.op (mat side a) (T.op (mat (!side) b) w)=0:=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.cross a b)
 rw [cross_corner,map_zero,LinearMap.zero_apply,E.common] at H
 rw [E.common]
 simpa [superBracket,h,Module.End.mul_apply,add_comm] using H.symm

lemma cross_SQ(i j:Fin 2)(w:V):
 S T i (Q R j w)+Q R j (S T i w)=0:=by
 simpa [S,Q,mat] using cross_anti R T E (.Q j) (.S i) rfl w
lemma cross_SL(i:Fin 2)(w:V):
 S T i (L R w)=L R (S T i w):=by
 simpa [S,L,mat] using cross_comm R T E .L (.S i) rfl w
lemma cross_QQ(i j:Fin 2)(w:V):
 Q T i (Q R j w)= -Q R j (Q T i w):=by
 apply eq_neg_of_add_eq_zero_left
 simpa [Q,mat] using cross_anti R T E (.Q j) (.Q i) rfl w

lemma cross_evenQ(b:Gen)(h:grade b=false)(a:Fin 2)(w:V):
 T.op (mat (!side) b) (Q R a w)=Q R a (T.op (mat (!side) b) w):=by
 simpa [Q,mat] using cross_comm R T E (.Q a) b (by change grade b=false;exact h) w
lemma cross_evenL(b:Gen)(w:V):
 T.op (mat (!side) b) (L R w)=L R (T.op (mat (!side) b) w):=by
 simpa [L,mat] using cross_comm R T E .L b rfl w

lemma cross_even_low(b:Gen)(h:grade b=false)(w:V)(j:ℝ)(lam:ℂ)
 (hw:T.op (mat (!side) b) w=lam • w):
 T.op (mat (!side) b) (lowDesc R w j)=lam • lowDesc R w j:=by
 unfold lowDesc
 rw [map_sub,map_smul,cross_evenQ R T E b h 1,cross_evenQ R T E b h 0,
  cross_evenL R T E, hw,map_smul,map_smul,map_smul]
 module
lemma cross_even_second(b:Gen)(h:grade b=false)(w:V)(lam:ℂ)
 (hw:T.op (mat (!side) b) w=lam • w):
 T.op (mat (!side) b) (secondDesc R w)=lam • secondDesc R w:=by
 unfold secondDesc
 rw [cross_evenQ R T E b h,cross_evenQ R T E b h,hw,map_smul,map_smul]

lemma cross_S_killQ(i a:Fin 2)(w:V)(hw:S T i w=0):
 S T i (Q R a w)=0:=by
 simpa [hw] using cross_SQ R T E i a w
lemma cross_S_low(i:Fin 2)(w:V)(j:ℝ)(hw:S T i w=0):
 S T i (lowDesc R w j)=0:=by
 unfold lowDesc
 have H:S T i (L R w)=0:=by rw [cross_SL R T E,hw,map_zero]
 rw [map_sub,map_smul,cross_S_killQ R T E i 1 w hw,
   cross_S_killQ R T E i 0 (L R w) H,smul_zero,sub_zero]
lemma cross_S_second(i:Fin 2)(w:V)(hw:S T i w=0):
 S T i (secondDesc R w)=0:=by
 unfold secondDesc
 exact cross_S_killQ R T E i 0 (Q R 1 w) (cross_S_killQ R T E i 1 w hw)

theorem low_preserves_other_primary{v:V}{k l:ℝ}
 (p:Primary T v k l)(j:ℝ):Primary T (lowDesc R v j) k l:=by
 constructor
 · exact cross_S_low R T E 0 v j p.s0
 · exact cross_S_low R T E 1 v j p.s1
 · have H:=cross_even_low R T E .J rfl v j 0 (by change J T v=0 • v;rw [p.highest,zero_smul])
   change J T _=0 • _ at H
   simpa only [zero_smul] using H
 · exact cross_even_low R T E (.H 0) rfl v j _ p.h0
 · exact cross_even_low R T E (.H 1) rfl v j _ p.h1

theorem second_preserves_other_primary{v:V}{k l:ℝ}
 (p:Primary T v k l):Primary T (secondDesc R v) k l:=by
 constructor
 · exact cross_S_second R T E 0 v p.s0
 · exact cross_S_second R T E 1 v p.s1
 · have H:=cross_even_second R T E .J rfl v 0 (by change J T v=0 • v;rw [p.highest,zero_smul])
   change J T _=0 • _ at H
   simpa only [zero_smul] using H
 · exact cross_even_second R T E (.H 0) rfl v _ p.h0
 · exact cross_even_second R T E (.H 1) rfl v _ p.h1

#print axioms cross_comm
#print axioms cross_anti
#print axioms low_preserves_other_primary
#print axioms second_preserves_other_primary
end AdS5CFT4.SUSY.Super.Gap
