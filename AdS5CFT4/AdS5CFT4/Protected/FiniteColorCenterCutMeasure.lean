import AdS5CFT4.Protected.FiniteColorScalarBargmannGram
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
def centerCutColors(a:Fin n):(Fin N×({i:Fin n//i≠a}→Fin N))≃Coloring N n where
 toFun x i:=if h:i=a then x.1 else x.2 ⟨i,h⟩
 invFun u:=(u a,fun i=>u i.val)
 left_inv:=by
   rintro ⟨r,v⟩;apply Prod.ext
   · simp
   · funext i;simp [i.property]
 right_inv:=by intro u;funext i;by_cases h:i=a <;> simp [h]
def centerCutPerm(a:Fin n)(s:P n):P n:=Equiv.swap a (s a)*s
lemma center_cut_fixed(a:Fin n)(s:P n):centerCutPerm a s a=a:=by simp [centerCutPerm,Equiv.Perm.mul_apply]
def centerDiagonal(N:ℕ)(f:F):PolyF F N:=∑r:Fin N,X (f,r,r)
def centerCutTerm(f:Fin n→F)(a:Fin n)(s:P n)(u:Coloring N n):PolyF F N:=
 if u a=u (s a) then wordLiteral f s u (univ.erase a)*centerDiagonal N (f a) else 0
lemma center_fixed_word(f:Fin n→F)(a:Fin n)(s:P n)(H:s a=a)(r:Fin N)(v:{i:Fin n//i≠a}→Fin N):
 wordLiteral f s (centerCutColors a (r,v)) univ=wordLiteral f s (centerCutColors a (r,v)) (univ.erase a)*X (f a,r,r):=by
 unfold wordLiteral
 rw [←prod_erase_mul _ _ (mem_univ a)]
 simp [entry,centerCutColors,H]
lemma center_fixed_rest(f:Fin n→F)(a:Fin n)(s:P n)(H:s a=a)(r r':Fin N)(v:{i:Fin n//i≠a}→Fin N):
 wordLiteral f s (centerCutColors a (r,v)) (univ.erase a)=wordLiteral f s (centerCutColors a (r',v)) (univ.erase a):=by
 unfold wordLiteral
 apply prod_congr rfl;intro i hi
 have A:i≠a:=(mem_erase.mp hi).1
 have B:s i≠a:=fun E=>A (s.injective (E.trans H.symm))
 simp [entry,centerCutColors,A,B]
theorem actual_center_fixed_cut(hN:0<N)(f:Fin n→F)(a:Fin n)(s:P n)(H:s a=a):
 (∑u:Coloring N n,centerCutTerm f a s u)=(N:PolyF F N)*traceLiteral f s:=by
 let r0:Fin N:=⟨0,hN⟩
 unfold traceLiteral
 rw [←Equiv.sum_comp (centerCutColors a),←Equiv.sum_comp (centerCutColors a)]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
 conv_lhs=>rw [sum_comm]
 conv_rhs=>arg 2;rw [sum_comm]
 rw [mul_sum];apply sum_congr rfl;intro v _
 simp only [centerCutTerm,H,if_pos rfl]
 simp_rw [center_fixed_word f a s H,center_fixed_rest f a s H _ r0 v]
 simp [centerDiagonal,sum_mul,mul_sum,nsmul_eq_mul,Fintype.card_fin,mul_assoc]
lemma center_cut_rest(f:Fin n→F)(a:Fin n)(s:P n)(H:s a≠a)(v:{i:Fin n//i≠a}→Fin N)(r:Fin N):
 wordLiteral f (centerCutPerm a s) (centerCutColors a (r,v)) (univ.erase a)=wordLiteral f s (centerCutColors a (v ⟨s a,H⟩,v)) (univ.erase a):=by
 unfold wordLiteral
 apply prod_congr rfl;intro i hi
 have A:i≠a:=(mem_erase.mp hi).1
 have B:s i≠s a:=fun E=>A (s.injective E)
 by_cases C0:s i=a
 · simp [entry,centerCutColors,centerCutPerm,Equiv.Perm.mul_apply,A,H,C0]
 · have D:centerCutPerm a s i=s i:=by simp [centerCutPerm,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne C0 B]
   simp [entry,centerCutColors,A,C0,D]
theorem actual_center_nonfixed_cut(f:Fin n→F)(a:Fin n)(s:P n)(H:s a≠a):
 (∑u:Coloring N n,centerCutTerm f a s u)=traceLiteral (N:=N) f (centerCutPerm a s):=by
 unfold traceLiteral
 rw [←Equiv.sum_comp (centerCutColors a),←Equiv.sum_comp (centerCutColors a)]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
 conv_lhs=>rw [sum_comm]
 conv_rhs=>rw [sum_comm]
 apply sum_congr rfl;intro v _
 rw [sum_eq_single (v ⟨s a,H⟩)]
 · have G: centerCutTerm f a s (centerCutColors a (v ⟨s a,H⟩,v))=wordLiteral f s (centerCutColors a (v ⟨s a,H⟩,v)) (univ.erase a)*centerDiagonal N (f a):=by simp [centerCutTerm,centerCutColors,H]
   rw [G]
   simp_rw [center_fixed_word f a (centerCutPerm a s) (center_cut_fixed a s),center_cut_rest f a s H v]
   rw [←mul_sum];rfl
 · intro r _ E;simp [centerCutTerm,centerCutColors,H,E]
 · simp
#print axioms actual_center_fixed_cut
#print axioms actual_center_nonfixed_cut
end AdS5CFT4.Protected.MultiFlavorJM
