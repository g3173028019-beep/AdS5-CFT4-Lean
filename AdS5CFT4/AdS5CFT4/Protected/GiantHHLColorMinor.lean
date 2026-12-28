import AdS5CFT4.Protected.ExteriorSchur
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! Recovery reconstruction of the two-column antisymmetry responsible
for the true normal-ordered giant form factors. The differentiated
determinant entries remain the original N² Cartesian coordinates. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Finset MvPolynomial Exterior
variable {N:ℕ}
def weight {s:Finset (Fin N)}(p:Equiv.Perm s):Polys N:=((p.sign:ℤ):Polys N)
def rowWord {s:Finset (Fin N)}(p:Equiv.Perm s)(T:Finset s):Polys N:=∏j∈T,X ((p j:Fin N),(j:Fin N))
lemma pderiv_prod_zero {α:Type*}(e:Edge N)(T:Finset α)(f:α→Polys N)
 (h:∀i∈T,pderiv e (f i)=0):pderiv e (∏i∈T,f i)=0:=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp
 | insert a T ha ih=>rw [prod_insert ha,pderiv_mul,h a (mem_insert_self ..),zero_mul,ih (fun i hi=>h i (mem_insert_of_mem hi)),mul_zero,add_zero]
lemma deriv_word_out {s:Finset (Fin N)}(p:Equiv.Perm s)(T:Finset s)(a b:Fin N)
 (hb:∀i∈T,(i:Fin N)≠b):pderiv (a,b) (rowWord p T)=0:=by
 unfold rowWord;apply pderiv_prod_zero;intro i hi
 simp [pderiv_X,Pi.single_apply,Prod.ext_iff,Ne.symm (hb i hi)]
lemma deriv_word {s:Finset (Fin N)}(p:Equiv.Perm s)(T:Finset s)(a:Fin N)(b:s):
 pderiv (a,(b:Fin N)) (rowWord p T)=
 if b∈T ∧ (p b:Fin N)=a then rowWord p (T.erase b) else 0:=by
 classical
 by_cases hb:b∈T
 · have gone:=deriv_word_out p (T.erase b) a b (fun i hi h=> (mem_erase.mp hi).1 (Subtype.ext h))
   have factor:rowWord p T=X ((p b:Fin N),(b:Fin N))*rowWord p (T.erase b):=by unfold rowWord;exact (mul_prod_erase _ _ hb).symm
   rw [factor,pderiv_mul,gone,mul_zero,add_zero];simp [hb,pderiv_X,Pi.single_apply,Prod.ext_iff,eq_comm,ite_mul]
 · have gone:=deriv_word_out p T a b (fun i hi h=>hb ((Subtype.ext h) ▸ hi))
   simp [gone,hb]
lemma dweight {s:Finset (Fin N)}(p:Equiv.Perm s)(a b:Fin N):pderiv (a,b) (weight p)=0:=by
 unfold weight;exact (pderiv _).map_intCast _
lemma expand (s:Finset (Fin N)):minor s=∑p:Equiv.Perm s,weight p*rowWord p univ:=by rw [minor,Matrix.det_apply'];rfl
lemma outside {s:Finset (Fin N)} {a b:Fin N}(hb:b∉s):pderiv (a,b) (minor s)=0:=by
 rw [expand,map_sum]
 apply sum_eq_zero;intro p _
 rw [pderiv_mul,dweight,zero_mul,zero_add,deriv_word_out p _ a b (fun i _ h=>hb (h ▸ i.property)),mul_zero]
lemma two_words {s:Finset (Fin N)}(p:Equiv.Perm s)(a c:Fin N)(b d:s):
 pderiv (c,(d:Fin N)) (pderiv (a,(b:Fin N)) (rowWord p univ))=
 if d≠b ∧ (p b:Fin N)=a ∧ (p d:Fin N)=c then rowWord p ((univ.erase b).erase d) else 0:=by
 rw [deriv_word];simp only [mem_univ,true_and]
 by_cases hb:(p b:Fin N)=a
 · rw [if_pos hb,deriv_word];simp [hb,mem_erase,mem_univ]
 · simp [hb]
theorem second_minor {s:Finset (Fin N)}(a c:Fin N)(b d:s):
 pderiv (c,(d:Fin N)) (pderiv (a,(b:Fin N)) (minor s))=
 ∑p:Equiv.Perm s,weight p*
 (if d≠b ∧ (p b:Fin N)=a ∧ (p d:Fin N)=c then rowWord p ((univ.erase b).erase d) else 0):=by
 rw [expand];simp only [map_sum,pderiv_mul,dweight,zero_mul,zero_add,two_words]
lemma swap_word {s:Finset (Fin N)}(p:Equiv.Perm s)(b d:s):
 rowWord ((Equiv.swap b d).trans p) ((univ.erase b).erase d)=rowWord p ((univ.erase b).erase d):=by
 unfold rowWord;apply prod_congr rfl;intro i hi
 have hd: i≠d:=(mem_erase.mp hi).1
 have hb: i≠b:=(mem_erase.mp (mem_erase.mp hi).2).1
 simp [Equiv.swap_apply_of_ne_of_ne hb hd]
theorem column_antisym (s:Finset (Fin N))(a b c d:Fin N):
 pderiv (c,d) (pderiv (a,b) (minor s))= -pderiv (a,d) (pderiv (c,b) (minor s)):=by
 by_cases hb:b∈s
 · by_cases hd:d∈s
   · let B:s:=⟨b,hb⟩;let D:s:=⟨d,hd⟩
     change pderiv (c,(D:Fin N)) (pderiv (a,(B:Fin N)) (minor s))= -pderiv (a,(D:Fin N)) (pderiv (c,(B:Fin N)) (minor s))
     rw [second_minor,second_minor]
     by_cases h:B=D
     · have hd':D=B:=h.symm;simp [hd']
     · let E:Equiv.Perm (Equiv.Perm s):=Equiv.mulRight (Equiv.swap B D)
       let G:=fun p:Equiv.Perm s=>weight p*(if D≠B ∧ (p B:Fin N)=c ∧ (p D:Fin N)=a then rowWord p ((univ.erase B).erase D) else 0)
       have H:=Equiv.sum_comp E G
       change _= -(∑p,G p)
       rw [←H]
       rw [←Finset.sum_neg_distrib]
       apply sum_congr rfl;intro p _
       have es:E p=(Equiv.swap B D).trans p:=rfl
       have sg:weight (E p)= -weight p:=by rw [es];simp [weight,Equiv.Perm.sign_trans,Equiv.Perm.sign_swap h]
       unfold G;rw [sg,es,swap_word]
       simp [h,Ne.symm h,Equiv.swap_apply_left,Equiv.swap_apply_right, and_comm] <;>split <;>ring 
   · rw [pderiv_comm (c,d) (a,b),pderiv_comm (a,d) (c,b),outside hd,outside hd,map_zero,map_zero,neg_zero]
 · rw [outside hb,outside hb,map_zero,map_zero,neg_zero]
theorem full_antisym(N J:ℕ)(a b c d:Fin N):
 pderiv (c,d) (pderiv (a,b) (column N J))= -pderiv (a,d) (pderiv (c,b) (column N J)):=by
 unfold column;simp only [map_sum,←Finset.sum_neg_distrib];apply sum_congr rfl;intro s _;exact column_antisym s a b c d
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.full_antisym
