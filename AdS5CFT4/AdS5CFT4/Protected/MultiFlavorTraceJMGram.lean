import AdS5CFT4.Protected.MultiFlavorTraceJMColor
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open scoped Classical
abbrev P(n:ℕ):=TraceType n
def W(N:ℕ){n:ℕ}(p:P n):ℂ:=(count N p:ℂ)
lemma w_fixed(N:ℕ){n:ℕ}(e:P n):W N (dec 0 e)=(N:ℂ)*W N e:=by unfold W;exact_mod_cast actual_fixed_weight N e
lemma w_insert(N:ℕ){n:ℕ}(e:P n)(k:Fin n):W N (dec k.succ e)=W N e:=by unfold W;exact_mod_cast actual_insert_weight N e k
def entry{F:Type*}{N n:ℕ}(f:Fin n→F)(s:P n)(u:Coloring N n)(i:Fin n):F×(Fin N×Fin N):=(f i,u i,u (s i))
def marked{F:Type*}{n:ℕ}(N:ℕ)(f:Fin n→F)(s t:P n):ℕ:=
 ∑ p:P n,∑ u:Coloring N n,∑ v:Coloring N n,if entry f t v ∘ p=entry f s u then 1 else 0
lemma matching_perm{F:Type*}{N n:ℕ}(f:Fin n→F)(I:Function.Injective f)(s t p:P n)(u v:Coloring N n)
 (H:entry f t v∘p=entry f s u):p=1:=by
 apply Equiv.ext;intro i
 change p i=i
 apply I
 exact congrArg Prod.fst (congrFun H i)
lemma matching_one{F:Type*}{N n:ℕ}(f:Fin n→F)(s t:P n)(u v:Coloring N n):
 entry f t v∘(1:P n)=entry f s u↔v=u∧consistent (t*s⁻¹) u:=by
 constructor
 · intro H
   have E(i:Fin n):v i=u i:=by simpa [entry,Function.comp_def] using congrArg (fun q=>q.2.1) (congrFun H i)
   have J(i:Fin n):v (t i)=u (s i):=by simpa [entry,Function.comp_def] using congrArg (fun q=>q.2.2) (congrFun H i)
   have V:v=u:=funext E
   refine ⟨V,fun i=>?_⟩
   rw [V] at J
   simpa [Equiv.Perm.mul_apply] using J (s⁻¹ i)
 · rintro ⟨hv,H⟩;subst v;funext i
   have E:=H (s i)
   have D:u (t i)=u (s i):=by simpa [Equiv.Perm.mul_apply] using E
   simp [entry,Function.comp_def,D]
theorem actual_marked_count{F:Type*}{n:ℕ}(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(s t:P n):marked N f s t=count N (t*s⁻¹):=by
 unfold marked
 rw [sum_eq_single 1]
 · simp_rw [matching_one]
   have E:(∑ u:Coloring N n,∑ v:Coloring N n,if v=u∧consistent (t*s⁻¹) u then (1:ℕ) else 0)=∑ u:Coloring N n,if consistent (t*s⁻¹) u then (1:ℕ) else 0:=by
     apply sum_congr rfl;intro u _;by_cases H:consistent (t*s⁻¹) u <;> simp [H]
   rw [E,count];simp [Good,Fintype.card_subtype]
 · intro p _ H;apply sum_eq_zero;intro u _;apply sum_eq_zero;intro v _
   have E:¬entry f t v∘p=entry f s u:=fun A=>H (matching_perm f I s t p u v A)
   simp [E]
 · simp
theorem actual_gram{F:Type*}{n:ℕ}(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(s t:P n):
 (marked N f s t:ℂ)=W N (t*s⁻¹):=by unfold W;exact_mod_cast actual_marked_count N f I s t
def G(N:ℕ){n:ℕ}(v:P n→ℂ)(s:P n):ℂ:=∑ q:P n,W N q*v (q*s)
theorem actual_G {F:Type*}{n:ℕ}(N:ℕ)(f:Fin n→F)(I:Function.Injective f)(v:P n→ℂ)(s:P n)(Gentry:P n→P n→ℂ)
 (Measured:∀s t,Gentry s t=(marked N f s t:ℂ)):
 (∑ t:P n,Gentry s t*v t)=G N v s:=by
 simp_rw [Measured,actual_gram N f I]
 rw [←Equiv.sum_comp (Equiv.mulRight s)]
 simp [G,mul_assoc]
def embedG(N:ℕ){n:ℕ}(v:P (n+1)→ℂ)(s:P (n+1)):ℂ:=∑ e:P n,W N e*v (extP e*s)
def J(N:ℕ){n:ℕ}(v:P (n+1)→ℂ)(s:P (n+1)):ℂ:=(N:ℂ)*v s+∑ i:Fin n,v (Equiv.swap 0 i.succ*s)
theorem actual_factor(N:ℕ){n:ℕ}(v:P (n+1)→ℂ)(s:P (n+1)):G N v s=embedG N (J N v) s:=by
 unfold G embedG
 conv_lhs=>rw [←Equiv.sum_comp (Equiv.Perm.decomposeFin.symm : Fin (n+1)×P n ≃ P (n+1)),Fintype.sum_prod_type,sum_comm]
 apply sum_congr rfl;intro e _
 change (∑ p:Fin (n+1),W N (dec p e)*v (dec p e*s))=W N e*J N v (extP e*s)
 rw [Fin.sum_univ_succ,w_fixed]
 simp_rw [w_insert]
 change (N:ℂ)*W N e*v (extP e*s)+(∑ i:Fin n,W N e*v (dec i.succ e*s))=_
 simp_rw [actual_decompose]
 rw [J,mul_add,mul_sum]
 simp only [mul_assoc,mul_left_comm (N:ℂ) (W N e)]
def row(N n:ℕ):ℂ:=∑ p:P n,W N p
lemma row_step(N n:ℕ):row N (n+1)=((N:ℂ)+n)*row N n:=by
 unfold row
 conv_lhs=>rw [←Equiv.sum_comp (Equiv.Perm.decomposeFin.symm : Fin (n+1)×P n ≃ P (n+1)),Fintype.sum_prod_type,sum_comm]
 rw [mul_sum];apply sum_congr rfl;intro e _
 change (∑ i:Fin (n+1),W N (dec i e))=_
 rw [Fin.sum_univ_succ,w_fixed]
 simp_rw [w_insert]
 simp [sum_const,nsmul_eq_mul];ring
def emptyGood(N:ℕ)(p:P 0):Good N p≃PUnit.{1} where
 toFun _:=PUnit.unit
 invFun _:=⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
 left_inv u:=by apply Subtype.ext;funext i;exact Fin.elim0 i
 right_inv u:=by cases u;rfl
lemma w_zero(N:ℕ)(p:P 0):W N p=1:=by
 unfold W count
 simpa using congrArg (fun n:ℕ=>(n:ℂ)) (Fintype.card_congr (emptyGood N p))
lemma row_zero(N:ℕ):row N 0=1:=by simp [row,w_zero,Fintype.card_perm]
theorem actual_row_sum(N n:ℕ):row N n=(N.ascFactorial n:ℂ):=by
 induction n with
 | zero=>simp [row_zero]
 | succ n ih=>rw [row_step,ih,Nat.ascFactorial_succ];push_cast;ring
def sgn{n:ℕ}(p:P n):ℂ:=((Equiv.Perm.sign p:ℤˣ):ℤ)
lemma sgn_mul{n:ℕ}(p q:P n):sgn (p*q)=sgn p*sgn q:=by simp [sgn,Equiv.Perm.sign_mul]
lemma sgn_fixed{n:ℕ}(e:P n):sgn (dec 0 e)=sgn e:=by simp [sgn,dec,Equiv.Perm.decomposeFin.symm_sign]
lemma sgn_insert{n:ℕ}(e:P n)(k:Fin n):sgn (dec k.succ e)= -sgn e:=by simp [sgn,dec,Equiv.Perm.decomposeFin.symm_sign]
def signedRow(N n:ℕ):ℂ:=∑ p:P n,sgn p*W N p
lemma signed_step(N n:ℕ):signedRow N (n+1)=((N:ℂ)-n)*signedRow N n:=by
 unfold signedRow
 conv_lhs=>rw [←Equiv.sum_comp (Equiv.Perm.decomposeFin.symm : Fin (n+1)×P n ≃ P (n+1)),Fintype.sum_prod_type,sum_comm]
 rw [mul_sum];apply sum_congr rfl;intro e _
 change (∑ i:Fin (n+1),sgn (dec i e)*W N (dec i e))=_
 rw [Fin.sum_univ_succ,sgn_fixed,w_fixed]
 simp_rw [sgn_insert,w_insert]
 simp [sum_const,nsmul_eq_mul];ring
lemma sgn_empty(p:P 0):sgn p=1:=by have H:p=1:=Subsingleton.elim _ _;simp [H,sgn]
lemma signed_zero(N:ℕ):signedRow N 0=1:=by simp [signedRow,sgn_empty,w_zero,Fintype.card_perm]
theorem actual_signed_sum(N n:ℕ):signedRow N n=∏ i∈range n,((N:ℂ)-i):=by
 induction n with
 | zero=>simp [signed_zero]
 | succ n ih=>rw [signed_step,ih,prod_range_succ,mul_comm]
theorem trivial_eigen(N n:ℕ)(s:P n):G N (fun _=>1) s=(N.ascFactorial n:ℂ):=by simpa [G,row] using actual_row_sum N n
theorem sign_eigen(N n:ℕ)(s:P n):G N (fun p=>sgn p) s=(∏ i∈range n,((N:ℂ)-i))*sgn s:=by
 unfold G; simp_rw [sgn_mul]
 rw [←actual_signed_sum, signedRow,sum_mul]
 apply sum_congr rfl;intro p _;ring
#print axioms actual_gram
#print axioms actual_G
#print axioms actual_factor
#print axioms actual_row_sum
#print axioms actual_signed_sum
#print axioms sign_eigen
end AdS5CFT4.Protected.MultiFlavorJM
