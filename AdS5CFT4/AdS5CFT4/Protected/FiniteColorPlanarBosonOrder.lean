import AdS5CFT4.SUSY.FullMixedPermAction
import Mathlib.Data.List.FinRange
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Equiv
open scoped Classical BigOperators
lemma scalar_odd_false {K:ℕ}(a:Label K 0):odd a=false:=by
 cases a with
 | inl a=>rfl
 | inr a=>exact Fin.elim0 a
lemma scalar_koszul_one {K:ℕ}(a b:Label K 0):koszul a b=1:=by simp [koszul,scalar_odd_false]
lemma scalar_prefix_prod {K:ℕ}(a:Label K 0)(w:List (Label K 0)):(w.map (koszul a)).prod=1:=by
 induction w with
 |nil=>rfl
 |cons b w ih=>simp only [List.map_cons,List.prod_cons,scalar_koszul_one,ih,mul_one]
lemma actual_scalar_phase {K m:ℕ}(a:Fin (m+2)→Label K 0)(r:Fin (m+2))(j:Fin (m+1)):labelPhase a r j=1:=by
 unfold labelPhase labelPrefix
 rw [scalar_prefix_prod,scalar_prefix_prod,one_mul]
lemma actual_scalar_word_reorder {K N:ℕ}{w v:Word K 0 N}(h:w.Perm v):wordState w=wordState v:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simpa only [wordState] using congrArg (fun z:Mix K 0 N=>create a z) ih
 |swap a b l=>
   have E:=congrArg (fun A:Op K 0 N=>A (wordState l)) (creation_exchange b a)
   simpa only [wordState,scalar_koszul_one,one_smul,Module.End.mul_apply] using E
 |trans h₁ h₂ ih₁ ih₂=>exact ih₁.trans ih₂
theorem actual_scalar_trace_reorder {K N n:ℕ}(a:Fin n→Label K 0)(p τ:Equiv.Perm (Fin n)):
 permTrace (N:=N) (a∘τ) (reorderTrace p τ)=permTrace a p:=by
 unfold permTrace
 conv_lhs=>rw [←Equiv.sum_comp (colorReindex (N:=N) τ)]
 apply sum_congr rfl;intro c _
 have E:(fun i:Fin n=>((a∘τ) i,colorReindex (N:=N) τ c i,colorReindex (N:=N) τ c ((reorderTrace p τ) i)))=(fun i:Fin n=>(a i,c i,c (p i)))∘τ:=by
   funext i; exact Prod.ext rfl (reindexed_edge p τ c i)
 rw [E]
 exact actual_scalar_word_reorder (τ.ofFn_comp_perm (fun i:Fin n=>(a i,c i,c (p i))))
lemma scalar_mark_same {K m:ℕ}(a:Fin (m+2)→Label K 0)(r:Fin (m+2))(j:Fin (m+1)):
 markLabels (a r,a (secondSlot r j)) a r j=a∘markedOrder r j:=by
 funext i
 refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun k=>?_) i) i <;>
   simp only [markLabels,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,markOrder_zero,markOrder_one,markOrder_rest]
lemma scalar_mark_swap {K m:ℕ}(a:Fin (m+2)→Label K 0)(r:Fin (m+2))(j:Fin (m+1)):
 markLabels (a (secondSlot r j),a r) a r j=a∘swappedMarkedOrder r j:=by
 funext i
 refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun k=>?_) i) i <;>
   simp only [markLabels,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,swapMark_zero,swapMark_one,swapMark_rest]
def graphSwap {n:ℕ}(p:Equiv.Perm (Fin n))(r s:Fin n):Equiv.Perm (Fin n):=Equiv.swap r s*p*Equiv.swap r s
lemma graph_swap_invol {n:ℕ}(p:Equiv.Perm (Fin n))(r s:Fin n):graphSwap (graphSwap p r s) r s=p:=by simp [graphSwap,mul_assoc]
lemma reorder_swap_read {n:ℕ}(p τ:Equiv.Perm (Fin n))(r s:Fin n):
 reorderTrace p (τ.trans (Equiv.swap r s))=reorderTrace (graphSwap p r s) τ:=by
 apply Equiv.ext;intro i
 change τ.symm ((Equiv.swap r s).symm (p (Equiv.swap r s (τ i))))=τ.symm (Equiv.swap r s (p (Equiv.swap r s (τ i))))
 rfl
#print axioms actual_scalar_word_reorder
#print axioms actual_scalar_trace_reorder
#print axioms scalar_mark_same
#print axioms scalar_mark_swap
#print axioms reorder_swap_read
end AdS5CFT4.SUSY.FullMixed
