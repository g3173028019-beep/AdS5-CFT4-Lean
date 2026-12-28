import AdS5CFT4.Protected.SO6TwoFlavorWick
import AdS5CFT4.Protected.SO6TracePairKernel
/-! The actual four allowed two-flavor Wick permutations acting
on the original color tensors. Cyclic trace equivalence reduces
them to six permutations fixing the first slot and three pair
tensors. Their relative products are independently finite checked. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset Equiv
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
def S(B:TraceBasis N ι)(i:Fin 6)(u:Fin 4→ι):ℂ:=coeffA B (u∘sixPerm i)
def Q(B:TraceBasis N ι)(i:Fin 6)(u:Fin 4→ι):ℂ:=coeffC B (u∘sixPerm i)

def relative:Fin 6→Fin 6→Fin 6:=
 !![0,1,2,3,4,5;
    1,0,5,4,3,2;
    2,4,0,5,1,3;
    3,5,4,0,2,1;
    5,3,1,2,0,4;
    4,2,3,1,5,0]
lemma relative_perm(i j:Fin 6):(sixPerm i).symm * sixPerm j = sixPerm (relative i j):=by
 have H:∀i j:Fin 6,(sixPerm i).symm*sixPerm j=sixPerm (relative i j):=by decide +kernel
 exact H i j

theorem SS(B:TraceBasis N ι)(i j:Fin 6):
 (∑u:Fin 4→ι,S B i u*S B j u)=
 if relative i j=0 then fourSame B else if relative i j=1 then fourRev B else fourCross B:=by
 unfold S
 rw [true_trace_overlap,relative_perm,all_six_color_kernels]
theorem SQ(B:TraceBasis N ι)(hN:0<N)(i j:Fin 6):
 (∑u:Fin 4→ι,S B i u*Q B j u)=
 if deltaKind (relative i j)=1 then -colDim N/(N:ℂ) else colDim N^2/(N:ℂ):=
 trace_pair_overlap B hN (sixPerm i) (sixPerm j) (relative i j) (relative_perm i j)
theorem QQ(B:TraceBasis N ι)(hN:0<N)(i j:Fin 6):
 (∑u:Fin 4→ι,Q B i u*Q B j u)=if deltaKind i=deltaKind j then colDim N^2 else colDim N:=
 pair_pair_overlap B hN i j

lemma trace_norm_perm(B:TraceBasis N ι)(u:Fin 4→ι)(p:Perm (Fin 4))(i:Fin 6)
 (H:normPerm p=sixPerm i):coeffA B (u∘p)=S B i u:=by
 have E:=trace_rot B (u∘p) (p.symm 0)
 change coeffA B (u∘normPerm p)=coeffA B (u∘p) at E
 rw [H] at E
 exact E.symm

lemma symA(B:TraceBasis N ι)(u:Fin 4→ι):
 pairSym (coeffA B) u=(S B 0 u+S B 4 u+S B 2 u+S B 1 u)/4:=by
 unfold pairSym
 rw [trace_norm_perm B u swap01 4 (by decide +kernel),
     trace_norm_perm B u swap23 2 (by decide +kernel),
     trace_norm_perm B u (swap01*swap23) 1 (by decide +kernel)]
 rfl
lemma B_as_S(B:TraceBasis N ι)(u:Fin 4→ι):coeffB B u=S B 3 u:=rfl
lemma symB(B:TraceBasis N ι)(u:Fin 4→ι):
 pairSym (coeffB B) u=(S B 3 u+S B 5 u)/2:=by
 unfold pairSym
 simp only [B_as_S,S]
 change (coeffA B (u∘sixPerm 3)+coeffA B (u∘(swap01*sixPerm 3:Perm (Fin 4)))+
    coeffA B (u∘(swap23*sixPerm 3:Perm (Fin 4)))+
    coeffA B (u∘((swap01*swap23)*sixPerm 3:Perm (Fin 4))))/4=_
 rw [trace_norm_perm B u (swap01*sixPerm 3) 5 (by decide +kernel),
     trace_norm_perm B u (swap23*sixPerm 3) 5 (by decide +kernel),
     trace_norm_perm B u ((swap01*swap23)*sixPerm 3) 3 (by decide +kernel)]
 unfold S;ring

lemma Q0(B:TraceBasis N ι)(u:Fin 4→ι):Q B 0 u=deltaTensor 0 u:=coeffC_delta B u
lemma Q1(B:TraceBasis N ι)(u:Fin 4→ι):Q B 1 u=deltaTensor 2 u:=delta_permuted B 1 u
lemma Q3(B:TraceBasis N ι)(u:Fin 4→ι):Q B 3 u=deltaTensor 1 u:=delta_permuted B 3 u

lemma symC(B:TraceBasis N ι)(u:Fin 4→ι):pairSym (coeffC B) u=Q B 0 u:=by
 unfold pairSym
 simp_rw [coeffC_delta,Q0]
 unfold deltaTensor
 change (((if u 0=u 1∧u 2=u 3 then (1:ℂ) else 0)+
   (if u 1=u 0∧u 2=u 3 then 1 else 0)+(if u 0=u 1∧u 3=u 2 then 1 else 0)+
   (if u 1=u 0∧u 3=u 2 then 1 else 0))/4)=_
 by_cases H:u 0=u 1 <;>by_cases J:u 2=u 3 <;>norm_num [H,J,eq_comm]

lemma symE(B:TraceBasis N ι)(u:Fin 4→ι):pairSym (coeffE B) u=(Q B 3 u+Q B 1 u)/2:=by
 unfold pairSym
 simp_rw [coeffE_delta,Q3,Q1]
 unfold deltaTensor
 change (((if u 0=u 2∧u 1=u 3 then (1:ℂ) else 0)+
   (if u 1=u 2∧u 0=u 3 then 1 else 0)+(if u 0=u 3∧u 1=u 2 then 1 else 0)+
   (if u 1=u 3∧u 0=u 2 then 1 else 0))/4)=_
 split_ifs <;>norm_num <;>grind

lemma conjA(B:TraceBasis N ι)(H:HermitianColor B)(u:Fin 4→ι):
 conj (coeffA B u)=S B 1 u:=trace_conjugate B H u
lemma conjB(B:TraceBasis N ι)(H:HermitianColor B)(u:Fin 4→ι):
 conj (coeffB B u)=S B 5 u:=by
 rw [B_as_S,S,trace_conjugate B H]
 have E:(sixPerm 3*sixPerm 1:Perm (Fin 4))=sixPerm 5:=by decide +kernel
 change coeffA B (u∘(sixPerm 3*sixPerm 1:Perm (Fin 4)))=_
 rw [E]
 rfl
lemma conjC(B:TraceBasis N ι)(u:Fin 4→ι):conj (coeffC B u)=Q B 0 u:=by
 rw [coeffC_delta,delta_real,Q0]
lemma conjE(B:TraceBasis N ι)(u:Fin 4→ι):conj (coeffE B u)=Q B 3 u:=by
 rw [coeffE_delta,delta_real,Q3]

#print axioms SS
#print axioms SQ
#print axioms QQ
#print axioms symA
#print axioms symB
#print axioms symC
#print axioms symE
end AdS5CFT4.Protected.RectangularGram
