import AdS5CFT4.Protected.SO6QuarticPacketFields
/-! The 24 relative trace sewings reduce, by true cyclicity and
relabeling of generator slots, to the three independent measured
color contractions. This is a group reduction of the actual
color tensor, not a rank-by-rank Wick enumeration. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset Equiv
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def recolor(p:Perm (Fin 4)):(Fin 4→ι)≃(Fin 4→ι) where
 toFun u:=u∘p
 invFun u:=u∘p.symm
 left_inv u:=by funext i;simp [Function.comp_def]
 right_inv u:=by funext i;simp [Function.comp_def]

def rot(k:Fin 4):Perm (Fin 4):=Equiv.addRight k
lemma rotate_trace(B:TraceBasis N ι)(a b c d:ι):
 traceWord4 B d a b c=traceWord4 B a b c d:=by
 unfold traceWord4
 rw [Matrix.trace_mul_comm (eGen B a*eGen B b*eGen B c) (eGen B d)]
 simp [Matrix.mul_assoc]

lemma trace_rot(B:TraceBasis N ι)(u:Fin 4→ι)(k:Fin 4):
 coeffA B (u∘rot k)=coeffA B u:=by
 fin_cases k
 · rfl
 · change traceWord4 B (u 1) (u 2) (u 3) (u 0)=traceWord4 B (u 0) (u 1) (u 2) (u 3)
   exact (rotate_trace B (u 1) (u 2) (u 3) (u 0)).symm
 · change traceWord4 B (u 2) (u 3) (u 0) (u 1)=traceWord4 B (u 0) (u 1) (u 2) (u 3)
   rw [rotate_trace B (u 3) (u 0) (u 1) (u 2),rotate_trace]
 · change traceWord4 B (u 3) (u 0) (u 1) (u 2)=traceWord4 B (u 0) (u 1) (u 2) (u 3)
   exact rotate_trace B _ _ _ _

def normPerm(p:Perm (Fin 4)):Perm (Fin 4):=p*rot (p.symm 0)
def sixPerm(i:Fin 6):Perm (Fin 4):=
 ![1,Equiv.swap 1 3,Equiv.swap 2 3,Equiv.swap 1 2,
  Equiv.swap 1 2*Equiv.swap 2 3,Equiv.swap 2 3*Equiv.swap 1 2] i

lemma fix_first(p:Perm (Fin 4)):(normPerm p) 0=0:=by
 unfold normPerm rot
 change p (0+p.symm 0)=0
 simp

lemma fix_first_cases(p:Perm (Fin 4))(H:p 0=0):∃i:Fin 6,sixPerm i=p:=by
 have E:∀p:Perm (Fin 4),p 0=0→∃i:Fin 6,sixPerm i=p:=by decide +kernel
 exact E p H

def colorKernel(B:TraceBasis N ι)(p:Perm (Fin 4)):ℂ:=
 ∑u:Fin 4→ι,coeffA B u*coeffA B (u∘p)

theorem true_trace_overlap(B:TraceBasis N ι)(p q:Perm (Fin 4)):
 (∑u:Fin 4→ι,coeffA B (u∘p)*coeffA B (u∘q))=colorKernel B (p.symm*q):=by
 unfold colorKernel
 conv_lhs=>rw [←Equiv.sum_comp (recolor p.symm)]
 apply sum_congr rfl;intro u _
 have E:((recolor p.symm) u)∘p=u:=by funext i;simp [recolor,Function.comp_def]
 have F:((recolor p.symm) u)∘q=u∘((p.symm*q:Perm (Fin 4)):Fin 4→Fin 4):=rfl
 rw [E,F]

lemma kernel_rot_right(B:TraceBasis N ι)(p:Perm (Fin 4))(r:Fin 4):
 colorKernel B (p*rot r)=colorKernel B p:=by
 unfold colorKernel
 apply sum_congr rfl;intro u _
 rw [show u∘((p*rot r:Perm (Fin 4)):Fin 4→Fin 4)=(u∘p)∘rot r from rfl,trace_rot]
lemma kernel_rot_left(B:TraceBasis N ι)(p:Perm (Fin 4))(r:Fin 4):
 colorKernel B (rot r*p)=colorKernel B p:=by
 unfold colorKernel
 conv_rhs=>rw [←Equiv.sum_comp (recolor (rot r))]
 apply sum_congr rfl;intro u _
 change coeffA B u*coeffA B ((u∘rot r)∘p)=coeffA B (u∘rot r)*coeffA B ((u∘rot r)∘p)
 rw [trace_rot]

lemma kernel_normal(B:TraceBasis N ι)(p:Perm (Fin 4)):colorKernel B (normPerm p)=colorKernel B p:=
 kernel_rot_right B p _

lemma kernel_same(B:TraceBasis N ι):colorKernel B (sixPerm 0)=fourSame B:=by
 unfold colorKernel fourSame
 rw [quartet_sum]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 change traceWord4 B a b c d*traceWord4 B a b c d=
   traceWord4 B a b c d*(eGen B d*(eGen B a*eGen B b*eGen B c)).trace
 have E:=rotate_trace B a b c d
 unfold traceWord4 at E ⊢
 simpa [Matrix.mul_assoc] using congrArg (fun z:ℂ=>(eGen B a*eGen B b*eGen B c*eGen B d).trace*z) E.symm

lemma kernel_reverse(B:TraceBasis N ι):colorKernel B (sixPerm 1)=fourRev B:=by
 unfold colorKernel fourRev
 rw [quartet_sum]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 change traceWord4 B a b c d*traceWord4 B a d c b=
   traceWord4 B a b c d*(eGen B d*(eGen B c*eGen B b*eGen B a)).trace
 unfold traceWord4
 -- equivalently rotate the first factor of the reversed trace to its end
 have E:((eGen B a*eGen B d*eGen B c)*eGen B b).trace=
    (eGen B d*(eGen B c*eGen B b*eGen B a)).trace:=by
    simp_rw [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (eGen B a) (eGen B d*(eGen B c*eGen B b))]
    simp [Matrix.mul_assoc]
 rw [E]

lemma kernel_cross(B:TraceBasis N ι):colorKernel B (sixPerm 5)=fourCross B:=by
 unfold colorKernel fourCross
 rw [quartet_sum]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 change traceWord4 B a b c d*traceWord4 B a d b c=
   traceWord4 B a b c d*(eGen B d*(eGen B b*eGen B c*eGen B a)).trace
 unfold traceWord4
 have E:((eGen B a*eGen B d*eGen B b)*eGen B c).trace=
   (eGen B d*(eGen B b*eGen B c*eGen B a)).trace:=by
   simp_rw [Matrix.mul_assoc]
   rw [Matrix.trace_mul_comm (eGen B a) (eGen B d*(eGen B b*eGen B c))]
   simp [Matrix.mul_assoc]
 rw [E]

lemma cross_orbit(B:TraceBasis N ι)(k:Fin 4):
 colorKernel B (normPerm (rot k*sixPerm 5))=fourCross B:=by
 rw [kernel_normal,kernel_rot_left,kernel_cross]

theorem all_six_color_kernels(B:TraceBasis N ι)(i:Fin 6):
 colorKernel B (sixPerm i)=
 if i=0 then fourSame B else if i=1 then fourRev B else fourCross B:=by
 fin_cases i
 · simpa using kernel_same B
 · simpa using kernel_reverse B
 · have E:normPerm (rot 3*sixPerm 5)=sixPerm 2:=by decide +kernel
   simpa [E] using cross_orbit B 3
 · have E:normPerm (rot 2*sixPerm 5)=sixPerm 3:=by decide +kernel
   simpa [E] using cross_orbit B 2
 · have E:normPerm (rot 1*sixPerm 5)=sixPerm 4:=by decide +kernel
   simpa [E] using cross_orbit B 1
 · simpa using kernel_cross B

#print axioms true_trace_overlap
#print axioms kernel_normal
#print axioms all_six_color_kernels
end AdS5CFT4.Protected.RectangularGram
