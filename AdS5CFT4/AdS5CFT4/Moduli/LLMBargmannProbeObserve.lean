import AdS5CFT4.Moduli.LLMBargmannProbeMarks
/-! Actual normalized marked observables of the occupied complex
Slater sea. Every expectation is integrated against the original
N-variable determinant squared in the complex Gaussian measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open MeasureTheory Finset
open scoped BigOperators ComplexConjugate
def expect{N:ℕ}(u:Fin N→ℕ)(F:(Fin N→ℂ)→ℂ):ℂ:=
 (∫x,weight u x*F x ∂ensemble (Fin N))/(N.factorial:ℂ)
def stat{N:ℕ}(f:ℂ→ℂ)(x:Fin N→ℂ):ℂ:=∑i,f (x i)
lemma marked1_int{n:ℕ}{u:Fin (n+1)→ℕ}{f:ℂ→ℂ}(hf:admissible u f)(j:Fin (n+1)):
 Integrable (fun x=>weight u x*f (x j)) (ensemble (Fin (n+1))):=by
 have E:=actual_weight_inserted_int u (hit j f) (fun i=>hit_good hf j i)
 simpa only [hit_product] using E
lemma marked2_int{n:ℕ}{u:Fin (n+2)→ℕ}{f g:ℂ→ℂ}(hf:admissible u f)(hg:admissible u g)
 (j:Fin (n+2))(l:Fin (n+1)):
 Integrable (fun x=>weight u x*(f (x j)*g (x (j.succAbove l)))) (ensemble (Fin (n+2))):=by
 have E:=actual_weight_inserted_int u (hit2 j (j.succAbove l) f g)
   (fun i=>hit2_good hf hg j (j.succAbove l) i)
 simpa only [hit2_product] using E
theorem actual_marked1{n:ℕ}{u:Fin (n+1)→ℕ}(hu:Function.Injective u){f:ℂ→ℂ}(hf:admissible u f)(j:Fin (n+1)):
 expect u (fun x=>f (x j))=(∑p:Perm (n+1),gram u f (p j) (p j))/(n+1).factorial:=by
 have E:=actual_weight_inserted u (hit j f) (fun i=>hit_good hf j i)
 unfold expect
 simp only [hit_product] at E
 rw [E]
 simp_rw [hit_gram hu,mul_assoc]
 -- Return to the explicit left-associated row product.
 congr 1
 apply sum_congr rfl
 intro p _
 simpa only [mul_assoc] using one_rows j (gram u f) p
def directExchange{N:ℕ}(u:Fin N→ℕ)(f g:ℂ→ℂ)(a b:Fin N):ℂ:=
 gram u f a a*gram u g b b-gram u f a b*gram u g b a
theorem actual_marked2{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g)(j:Fin (n+2))(l:Fin (n+1)):
 expect u (fun x=>f (x j)*g (x (j.succAbove l)))=
 (∑p:Perm (n+2),directExchange u f g (p j) (p (j.succAbove l)))/(n+2).factorial:=by
 have E:=actual_weight_inserted u (hit2 j (j.succAbove l) f g)
   (fun i=>hit2_good hf hg j (j.succAbove l) i)
 unfold expect
 simp only [hit2_product] at E
 rw [E]
 simp_rw [hit2_gram hu,mul_assoc]
 congr 1
 apply sum_congr rfl
 intro p _
 simpa only [doubleRow,directExchange,mul_assoc] using
   double_rows n (fun a b c d=>gram u f a b*gram u g c d) j l p
def traceProbe{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℂ):ℂ:=∑a,gram u f a a
theorem actual_stat_int{n:ℕ}{u:Fin (n+1)→ℕ}{f:ℂ→ℂ}(hf:admissible u f):
 Integrable (fun x=>weight u x*stat f x) (ensemble (Fin (n+1))):=by
 simp_rw [stat,mul_sum]
 exact integrable_finsetSum _ (fun j _=>marked1_int hf j)
theorem actual_stat{n:ℕ}{u:Fin (n+1)→ℕ}(hu:Function.Injective u){f:ℂ→ℂ}(hf:admissible u f):
 expect u (stat f)=traceProbe u f:=by
 unfold expect stat
 simp_rw [mul_sum]
 rw [integral_finsetSum _ (fun j _=>marked1_int hf j),sum_div]
 change (∑j:Fin (n+1),expect u (fun x=>f (x j)))=_
 simp_rw [actual_marked1 hu hf]
 rw [←sum_div,sum_comm]
 have E(p:Perm (n+1)):(∑j:Fin (n+1),gram u f (p j) (p j))=traceProbe u f:=
  Equiv.sum_comp p (fun a=>gram u f a a)
 simp_rw [E]
 simp [Fintype.card_perm,nsmul_eq_mul,Nat.factorial_ne_zero]
lemma reindex_double{n:ℕ}(u:Fin (n+2)→ℕ)(f g:ℂ→ℂ)(p:Perm (n+2)):
 (∑j:Fin (n+2),∑l:Fin (n+1),directExchange u f g (p j) (p (j.succAbove l)))=
 ∑a:Fin (n+2),∑b:Fin (n+2),directExchange u f g a b:=by
 have E(j:Fin (n+2)):(∑l:Fin (n+1),directExchange u f g (p j) (p (j.succAbove l)))=
   ∑k:Fin (n+2),directExchange u f g (p j) (p k):=by
  rw [Fin.sum_univ_succAbove _ j]
  simp [directExchange]
 have R(a:Fin (n+2)):(∑k:Fin (n+2),directExchange u f g a (p k))=
    ∑b:Fin (n+2),directExchange u f g a b:=Equiv.sum_comp p (directExchange u f g a)
 simp_rw [E,R]
 exact Equiv.sum_comp p (fun a=>∑b:Fin (n+2),directExchange u f g a b)
def statDistinct{n:ℕ}(f g:ℂ→ℂ)(x:Fin (n+2)→ℂ):ℂ:=
 ∑j:Fin (n+2),∑l:Fin (n+1),f (x j)*g (x (j.succAbove l))
theorem actual_distinct_int{n:ℕ}{u:Fin (n+2)→ℕ}{f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g):
 Integrable (fun x=>weight u x*statDistinct f g x) (ensemble (Fin (n+2))):=by
 simp_rw [statDistinct,mul_sum]
 exact integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun l _=>marked2_int hf hg j l))
theorem actual_distinct_stat{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g):
 expect u (statDistinct f g)=∑a:Fin (n+2),∑b:Fin (n+2),directExchange u f g a b:=by
 unfold expect statDistinct
 simp_rw [mul_sum]
 rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun l _=>marked2_int hf hg j l))]
 simp_rw [integral_finsetSum _ (fun l _=>marked2_int hf hg _ l),sum_div]
 change (∑j:Fin (n+2),∑l:Fin (n+1),expect u (fun x=>f (x j)*g (x (j.succAbove l))))=_
 simp_rw [actual_marked2 hu hf hg,←sum_div]
 have E:(∑j:Fin (n+2),∑l:Fin (n+1),∑p:Perm (n+2),
   directExchange u f g (p j) (p (j.succAbove l)))=
   ∑p:Perm (n+2),∑j:Fin (n+2),∑l:Fin (n+1),directExchange u f g (p j) (p (j.succAbove l)):=by
  have R(j:Fin (n+2)):(∑l:Fin (n+1),∑p:Perm (n+2),directExchange u f g (p j) (p (j.succAbove l)))=
     ∑p:Perm (n+2),∑l:Fin (n+1),directExchange u f g (p j) (p (j.succAbove l)):=sum_comm
  simp_rw [R]
  exact sum_comm
 rw [E]
 simp_rw [reindex_double]
 simp [Fintype.card_perm,nsmul_eq_mul,Nat.factorial_ne_zero]
#print axioms actual_stat
#print axioms actual_distinct_stat
end AdS5CFT4.Moduli.LLM.Probe
