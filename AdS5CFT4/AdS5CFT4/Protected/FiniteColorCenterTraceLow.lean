import AdS5CFT4.Protected.FiniteColorCenterDeleteMeasure
import AdS5CFT4.Protected.FiniteColorCenterLowerCommute
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N n:ℕ}
lemma actual_center_word_low(g:F)(f:Fin n→F)(s:P n)(u:Coloring N n)(S:Finset (Fin n)):
 HoloTrace.cLow g (wordLiteral f s u S)=∑i∈S,if f i=g∧u i=u (s i) then wordLiteral f s u (S.erase i) else 0:=by
 induction S using Finset.induction_on with
 |empty=>simp [wordLiteral,HoloTrace.cLow]
 |insert a S ha ih=>
   have W:wordLiteral f s u (insert a S)=X (entry f s u a)*wordLiteral f s u S:=by unfold wordLiteral;rw [prod_insert ha]
   have J:HoloTrace.cLow g (X (entry f s u a):PolyF F N)=(if f a=g∧u a=u (s a) then 1 else 0):=HoloTrace.cLow_X g (f a) (u a) (u (s a))
   rw [W,HoloTrace.cLow_mul,J,ih,sum_insert ha,erase_insert ha,mul_sum]
   simp only [ite_mul,one_mul,zero_mul]
   congr 1
   apply sum_congr rfl;intro i hi
   have A:a≠i:=fun E=>ha (E.symm ▸ hi)
   have B:a∉S.erase i:=fun E=>ha (mem_of_mem_erase E)
   have U:wordLiteral f s u ((insert a S).erase i)=X (entry f s u a)*wordLiteral f s u (S.erase i):=by
     rw [erase_insert_of_ne A];unfold wordLiteral;rw [prod_insert B]
   rw [U]
   by_cases H:f i=g∧u i=u (s i) <;> simp [H]
theorem actual_center_trace_low(hN:0<N)(g:F)(f:Fin (n+1)→F)(s:P (n+1)):
 HoloTrace.cLow g (traceLiteral (N:=N) f s)=∑i:Fin (n+1),if f i=g then (if s i=i then (N:PolyF F N)*deletedTrace N f i s else deletedTrace N f i s) else 0:=by
 unfold traceLiteral
 rw [HoloTrace.cLow_sum]
 simp_rw [actual_center_word_low]
 rw [sum_comm]
 apply sum_congr rfl;intro i _
 by_cases H:f i=g
 · simp only [H,true_and,if_pos rfl]
   change (∑u:Coloring N (n+1),centerLowCutTerm f i s u)=_
   exact actual_center_deleted_measure hN f i s
 · simp [H]
#print axioms actual_center_word_low
#print axioms actual_center_trace_low
end AdS5CFT4.Protected.MultiFlavorJM
