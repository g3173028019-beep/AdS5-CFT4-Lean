import AdS5CFT4.Protected.FiniteColorCenterFlavorRelabel
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N n:ℕ}
def prependFixedPerm(s:P n):P (n+1) where
 toFun:=Fin.cases 0 (fun i=>(s i).succ)
 invFun:=Fin.cases 0 (fun i=>(s.symm i).succ)
 left_inv:=by intro i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
 right_inv:=by intro i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
lemma prepend_fixed_zero(s:P n):prependFixedPerm s 0=0:=rfl
lemma prepend_delete_read(s:P n):deleteFixedPerm 0 (prependFixedPerm s) (prepend_fixed_zero s)=s:=by
 apply Equiv.ext;intro i
 have E:=delete_fixed_perm_read 0 (prependFixedPerm s) (prepend_fixed_zero s) i
 exact Fin.succ_injective n (by simpa [Fin.succAbove_zero,prependFixedPerm] using E)
theorem actual_prepend_trace_factor(N:ℕ)(g:F)(f:Fin n→F)(s:P n):
 traceLiteral (N:=N) (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) (prependFixedPerm s)=traceLiteral (N:=N) f s*centerDiagonal N g:=by
 have E:=actual_fixed_slot_factor (N:=N) (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) 0 (prependFixedPerm s) (prepend_fixed_zero s)
 have A:(Fin.cons (α:=fun _ : Fin (n+1)=>F) g f)∘(0:Fin (n+1)).succAbove=f:=by funext i;simp [Fin.succAbove_zero]
 rw [A,prepend_delete_read,Fin.cons_zero] at E
 exact E
theorem actual_center_raise_space(g:F)(f:Fin n→F)(x:PolyF F N)(X:x∈literalTraceSpan N f):
 (HoloTrace.obs [g]:PolyF F N)*x∈literalTraceSpan N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f):=by
 obtain ⟨v,V⟩:=X;change literalPacket N f v=x at V
 rw [HoloTrace.single_obs,←V]
 change centerDiagonal N g*literalPacket N f v∈_
 unfold literalPacket;rw [mul_sum];apply Submodule.sum_mem;intro s _
 rw [mul_left_comm (centerDiagonal N g),←MvPolynomial.smul_eq_C_mul]
 apply (literalTraceSpan N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f)).smul_mem
 rw [mul_comm,←actual_prepend_trace_factor N g f s]
 exact actual_literal_trace_mem N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) (prependFixedPerm s)
theorem actual_center_lower_space(hN:0<N)(g:F)(f:Fin n→F)(x:PolyF F N)(X:x∈literalTraceSpan N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f)):
 HoloTrace.cLow g x∈literalTraceSpan N f:=by
 obtain ⟨v,V⟩:=X;change literalPacket N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) v=x at V
 rw [←V];unfold literalPacket;rw [HoloTrace.cLow_sum]
 apply Submodule.sum_mem;intro s _
 rw [HoloTrace.cLow_mul,HoloTrace.cLow_C,zero_mul,zero_add,←MvPolynomial.smul_eq_C_mul]
 apply (literalTraceSpan N f).smul_mem
 rw [actual_center_trace_low hN g (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) s]
 apply Submodule.sum_mem;intro i _
 by_cases H:(Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) i=g
 · rw [if_pos H]
   have M:=actual_deleted_flavor_mem N g f i H s
   by_cases J:s i=i
   · rw [if_pos J,←map_natCast (C:ℂ→+*PolyF F N),←MvPolynomial.smul_eq_C_mul]
     exact (literalTraceSpan N f).smul_mem _ M
   · rw [if_neg J];exact M
 · rw [if_neg H];exact (literalTraceSpan N f).zero_mem
#print axioms actual_prepend_trace_factor
#print axioms actual_center_raise_space
#print axioms actual_center_lower_space
end AdS5CFT4.Protected.MultiFlavorJM
