import AdS5CFT4.Protected.SO6TraceCyclicKernel
/-! Three true pair tensors in the same generator slots, and
their complete contraction against a single color trace and
against each other. The trace-dual resolution already fixed
the finite-N parallel and alternating color factors. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset Equiv
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def deltaTensor(i:Fin 3)(u:Fin 4→ι):ℂ:=
 if i=0 then (if u 0=u 1 ∧ u 2=u 3 then 1 else 0) else
 if i=1 then (if u 0=u 2 ∧ u 1=u 3 then 1 else 0) else
 (if u 0=u 3 ∧ u 1=u 2 then 1 else 0)

lemma coeffC_delta(B:TraceBasis N ι)(u:Fin 4→ι):coeffC B u=deltaTensor 0 u:=by
 unfold coeffC traceWord2 deltaTensor
 simp_rw [eGen_pair]
 by_cases A:u 0=u 1 <;>by_cases B:u 2=u 3 <;>simp [A,B]
lemma coeffE_delta(B:TraceBasis N ι)(u:Fin 4→ι):coeffE B u=deltaTensor 1 u:=by
 unfold coeffE traceWord2 deltaTensor
 simp_rw [eGen_pair]
 by_cases A:u 0=u 2 <;>by_cases B:u 1=u 3 <;>norm_num [A,B]

def deltaKind:Fin 6→Fin 3:=![0,2,0,1,1,2]
lemma delta_permuted(B:TraceBasis N ι)(i:Fin 6)(u:Fin 4→ι):
 coeffC B (u∘sixPerm i)=deltaTensor (deltaKind i) u:=by
 rw [coeffC_delta]
 fin_cases i
 · rfl
 · change (if u 0=u 3 ∧ u 2=u 1 then (1:ℂ) else 0)=_
   unfold deltaKind deltaTensor
   norm_num
   by_cases H:u 2=u 1 <;>simp [H,eq_comm] <;>intro _ <;>exact Ne.symm H
 · change (if u 0=u 1 ∧ u 3=u 2 then (1:ℂ) else 0)=_
   unfold deltaKind deltaTensor
   norm_num
   by_cases H:u 3=u 2 <;>simp [H,eq_comm] <;>intro _ <;>exact Ne.symm H
 · rfl
 · change (if u 0=u 2 ∧ u 3=u 1 then (1:ℂ) else 0)=_
   unfold deltaKind deltaTensor
   norm_num
   by_cases H:u 3=u 1 <;>simp [H,eq_comm] <;>intro _ <;>exact Ne.symm H
 · rfl

lemma delta_real(i:Fin 3)(u:Fin 4→ι):conj (deltaTensor i u)=deltaTensor i u:=by
 unfold deltaTensor;split_ifs <;>simp

theorem trace_delta_kernel(B:TraceBasis N ι)(hN:0<N)(i:Fin 3):
 (∑u:Fin 4→ι,coeffA B u*deltaTensor i u)=
 if i=1 then -colDim N/(N:ℂ) else colDim N^2/(N:ℂ):=by
 rw [quartet_sum]
 fin_cases i
 · change (∑a:ι,∑b:ι,∑c:ι,∑d:ι,traceWord4 B a b c d*(if a=b∧c=d then 1 else 0))=_
   norm_num
   simp only [mul_ite,mul_one,mul_zero,ite_and]
   simp [Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,traceWord4,trace_four_parallel B hN]
 · change (∑a:ι,∑b:ι,∑c:ι,∑d:ι,traceWord4 B a b c d*(if a=c∧b=d then 1 else 0))=_
   norm_num
   simp only [mul_ite,mul_one,mul_zero,ite_and]
   simp [Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,traceWord4,trace_four_alternate B hN]
 · change (∑a:ι,∑b:ι,∑c:ι,∑d:ι,traceWord4 B a b c d*(if a=d∧b=c then 1 else 0))=_
   norm_num
   simp only [mul_ite,mul_one,mul_zero,ite_and]
   have E(a b:ι):traceWord4 B a b b a=traceWord4 B a a b b:=(rotate_trace B a b b a).symm
   simp [Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,E]
   simp_rw [traceWord4,trace_four_parallel B hN]

def deltaQuad(i:Fin 3)(a b c d:ι):ℂ:=
 if i=0 then (if a=b∧c=d then 1 else 0) else
 if i=1 then (if a=c∧b=d then 1 else 0) else
 (if a=d∧b=c then 1 else 0)
lemma delta_tuple(i:Fin 3)(a b c d:ι):deltaTensor i ![a,b,c,d]=deltaQuad i a b c d:=rfl
lemma indicator_mul(p q:Prop)[Decidable p][Decidable q]:
 (if p then (1:ℂ) else 0)*(if q then 1 else 0)=if p∧q then 1 else 0:=by
 by_cases H:p <;>by_cases J:q <;>simp [H,J]
lemma indicator_sq(p:Prop)[Decidable p]:(if p then (1:ℂ) else 0)^2=if p then 1 else 0:=by
 split_ifs <;>norm_num
def condPair(i:Fin 3)(a b c d:ι):Prop:=
 if i=0 then a=b∧c=d else if i=1 then a=c∧b=d else a=d∧b=c
lemma delta_condition(i:Fin 3)(a b c d:ι):deltaQuad i a b c d=if condPair i a b c d then (1:ℂ) else 0:=by
 unfold deltaQuad condPair
 split_ifs <;>simp_all
lemma distinct_conditions(a b c d:ι)(p q:Fin 3)(H:p≠q):
 condPair p a b c d∧condPair q a b c d ↔ a=b∧a=c∧a=d:=by
 fin_cases p <;>fin_cases q <;>norm_num at H
 all_goals norm_num [condPair]
 all_goals constructor <;>intro J <;>grind
lemma all_equal_indicator(a b c d:ι)(p q:Fin 3)(H:p≠q):
 deltaQuad p a b c d*deltaQuad q a b c d=if a=b∧a=c∧a=d then 1 else 0:=by
 rw [delta_condition,delta_condition,indicator_mul]
 by_cases E:condPair p a b c d∧condPair q a b c d
 · rw [if_pos E,if_pos ((distinct_conditions a b c d p q H).mp E)]
 · rw [if_neg E,if_neg (fun F=>E ((distinct_conditions a b c d p q H).mpr F))]

theorem delta_delta_kernel(B:TraceBasis N ι)(hN:0<N)(i j:Fin 3):
 (∑u:Fin 4→ι,deltaTensor i u*deltaTensor j u)=
 if i=j then colDim N^2 else colDim N:=by
 rw [quartet_sum]
 simp_rw [delta_tuple]
 have H:=actual_basis_card hN B
 by_cases K:i=j
 · subst j;rw [if_pos rfl]
   fin_cases i <;>simp [deltaQuad,indicator_mul,indicator_sq,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,H,colDim] <;>ring
 · rw [if_neg K]
   simp_rw [all_equal_indicator _ _ _ _ _ _ K,ite_and]
   simp [Finset.sum_ite_eq,Finset.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,H,colDim]

theorem trace_pair_overlap(B:TraceBasis N ι)(hN:0<N)(p q:Perm (Fin 4))(i:Fin 6)
 (I:(p.symm*q:Perm (Fin 4))=sixPerm i):
 (∑u:Fin 4→ι,coeffA B (u∘p)*coeffC B (u∘q))=
 if deltaKind i=1 then -colDim N/(N:ℂ) else colDim N^2/(N:ℂ):=by
 conv_lhs=>rw [←Equiv.sum_comp (recolor p.symm)]
 have E(u:Fin 4→ι):((recolor p.symm) u)∘p=u:=by funext a;simp [recolor,Function.comp_def]
 have F(u:Fin 4→ι):((recolor p.symm) u)∘q=u∘sixPerm i:=by
    change u∘((p.symm*q:Perm (Fin 4)):Fin 4→Fin 4)=_
    rw [I]
 simp_rw [E,F,delta_permuted,trace_delta_kernel B hN]

theorem pair_pair_overlap(B:TraceBasis N ι)(hN:0<N)(i j:Fin 6):
 (∑u:Fin 4→ι,coeffC B (u∘sixPerm i)*coeffC B (u∘sixPerm j))=
 if deltaKind i=deltaKind j then colDim N^2 else colDim N:=by
 simp_rw [delta_permuted,delta_delta_kernel B hN]

def HermitianColor(B:TraceBasis N ι):Prop:=∀a:ι,(eGen B a)ᴴ=eGen B a
lemma trace_conjugate(B:TraceBasis N ι)(H:HermitianColor B)(u:Fin 4→ι):
 conj (coeffA B u)=coeffA B (u∘sixPerm 1):=by
 unfold coeffA traceWord4
 change conj ((eGen B (u 0)*eGen B (u 1)*eGen B (u 2)*eGen B (u 3)).trace)=
  (eGen B (u 0)*eGen B (u 3)*eGen B (u 2)*eGen B (u 1)).trace
 change star ((eGen B (u 0)*eGen B (u 1)*eGen B (u 2)*eGen B (u 3)).trace)=_
 rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
     Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,H,H,H,H]
 have E:=rotate_trace B (u 3) (u 2) (u 1) (u 0)
 unfold traceWord4 at E
 simpa [Matrix.mul_assoc] using E.symm

#print axioms trace_delta_kernel
#print axioms delta_delta_kernel
#print axioms trace_pair_overlap
#print axioms trace_conjugate
end AdS5CFT4.Protected.RectangularGram
