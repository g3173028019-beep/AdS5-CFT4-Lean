import AdS5CFT4.Protected.MultiFlavorTraceCenterOne
/-! The original color-constrained subtraction term is exactly the
trace graph with the chosen slot made a singleton, except for the
separate fixed-point case where it is N times its own trace. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open MvPolynomial Finset
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def cutPerm(a:Fin n)(s:TraceType n):TraceType n:=Equiv.swap a (s a)*s
lemma cut_fixed(a:Fin n)(s:TraceType n):cutPerm a s a=a:=by
 simp [cutPerm,Equiv.Perm.mul_apply]

lemma fixed_split_word(f:Fin n→F)(a:Fin n)(s:TraceType n)(H:s a=a)
 (r:Fin N)(v:{j:Fin n//j≠a}→Fin N):
 word f s (splitColor a (r,v))=
 restWord f a s (splitColor a (r,v))*X (f a,(r,r)):=by
 unfold word restWord
 rw [←prod_erase_mul _ _ (mem_univ a)]
 simp [edge,edgeWord,splitColor,H]
lemma fixed_rest(f:Fin n→F)(a:Fin n)(s:TraceType n)(H:s a=a)
 (r r':Fin N)(v:{j:Fin n//j≠a}→Fin N):
 restWord f a s (splitColor a (r,v))=restWord f a s (splitColor a (r',v)):=by
 unfold restWord
 apply prod_congr rfl;intro i hi
 have A:i≠a:=(mem_erase.mp hi).1
 have B:s i≠a:=fun E=>A (s.injective (E.trans H.symm))
 simp [edge,edgeWord,splitColor,A,B]

theorem actual_fixed_cut(hN:0<N)(f:Fin n→F)(a:Fin n)(s:TraceType n)(H:s a=a):
 (∑u:Coloring N n,cutTerm f a s u)=(N:P F N)*trace f s:=by
 let r0:Fin N:=⟨0,hN⟩
 unfold trace
 rw [←Equiv.sum_comp (splitColor a),←Equiv.sum_comp (splitColor a)]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
 conv_lhs=>rw [sum_comm]
 conv_rhs=>arg 2;rw [sum_comm]
 rw [mul_sum]
 apply sum_congr rfl
 intro v _
 simp only [cutTerm,H,if_pos rfl]
 simp_rw [fixed_split_word f a s H,fixed_rest f a s H _ r0 v]
 simp [diagonalSum,sum_mul,mul_sum,nsmul_eq_mul,Fintype.card_fin,mul_assoc]

lemma cut_rest(f:Fin n→F)(a:Fin n)(s:TraceType n)(H:s a≠a)
 (v:{j:Fin n//j≠a}→Fin N)(r:Fin N):
 restWord f a (cutPerm a s) (splitColor a (r,v))=
 restWord f a s (splitColor a (v ⟨s a,H⟩,v)):=by
 unfold restWord
 apply prod_congr rfl;intro i hi
 have A:i≠a:=(mem_erase.mp hi).1
 have B:s i≠s a:=fun E=>A (s.injective E)
 by_cases C:s i=a
 · simp [edge,edgeWord,splitColor,cutPerm,Equiv.Perm.mul_apply,A,H,C]
 · have D:cutPerm a s i=s i:=by
     simp [cutPerm,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne C B]
   simp [edge,edgeWord,splitColor,A,C,D]

theorem actual_nonfixed_cut(f:Fin n→F)(a:Fin n)(s:TraceType n)(H:s a≠a):
 (∑u:Coloring N n,cutTerm f a s u)=trace f (cutPerm a s):=by
 unfold trace
 rw [←Equiv.sum_comp (splitColor a),←Equiv.sum_comp (splitColor a)]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
 conv_lhs=>rw [sum_comm]
 conv_rhs=>rw [sum_comm]
 apply sum_congr rfl
 intro v _
 rw [sum_eq_single (v ⟨s a,H⟩)]
 · have E:cutTerm f a s (splitColor a (v ⟨s a,H⟩,v))=
     restWord f a s (splitColor a (v ⟨s a,H⟩,v))*diagonalSum N (f a):=by simp [cutTerm,splitColor,H]
   rw [E]
   simp_rw [fixed_split_word f a (cutPerm a s) (cut_fixed a s),cut_rest f a s H v]
   rw [←mul_sum]
   rfl
 · intro r _ E
   simp [cutTerm,splitColor,H,E]
 · simp

theorem center_one_relation(hN:0<N)(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:TraceType n):
 centerOne N (f a) (trace (N:=N) f s)=
 if s a=a then 0 else trace f s-C ((N:ℂ)⁻¹)*trace f (cutPerm a s):=by
 rw [actual_one_trace f I]
 by_cases H:s a=a
 · rw [if_pos H,actual_fixed_cut hN f a s H,←mul_assoc]
   have E:(C ((N:ℂ)⁻¹):P F N)*(N:P F N)=1:=by
     rw [←map_natCast C N,←map_mul,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),map_one]
   rw [E,one_mul,sub_self]
 · rw [if_neg H,actual_nonfixed_cut f a s H]

#print axioms actual_fixed_cut
#print axioms actual_nonfixed_cut
#print axioms center_one_relation
end AdS5CFT4.Protected.MultiFlavorTrace
