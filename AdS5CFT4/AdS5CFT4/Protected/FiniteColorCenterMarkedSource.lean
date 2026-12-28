import AdS5CFT4.Protected.FiniteColorCenterCutMeasure
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
def literalCenterSet(N:ℕ)(A:Finset F):PolyF F N→ₐ[ℂ]PolyF F N:=
 aeval (fun e:F×Fin N×Fin N=>X e-if e.1∈A∧e.2.1=e.2.2 then C ((N:ℂ)⁻¹)*centerDiagonal N e.1 else 0)
lemma literal_center_one_X(f g:F)(i j:Fin N):
 literalCenterSet N {f} (X (g,i,j))=X (g,i,j)-(if g=f∧i=j then C ((N:ℂ)⁻¹)*centerDiagonal N f else 0):=by
 by_cases A:g=f
 · subst g;simp [literalCenterSet]
 · simp [literalCenterSet,A]
lemma literal_center_one_rest(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:P n)(u:Coloring N n):
 literalCenterSet N {f a} (wordLiteral f s u (univ.erase a))=wordLiteral f s u (univ.erase a):=by
 unfold wordLiteral
 rw [map_prod];apply prod_congr rfl;intro i H
 have K:f i≠f a:=fun E=>(mem_erase.mp H).1 (I E)
 simp [entry,literal_center_one_X,K]
lemma actual_center_one_word(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:P n)(u:Coloring N n):
 literalCenterSet N {f a} (wordLiteral f s u univ)=wordLiteral f s u univ-C ((N:ℂ)⁻¹)*centerCutTerm f a s u:=by
 have W:wordLiteral f s u univ=wordLiteral f s u (univ.erase a)*X (entry f s u a):=by
   unfold wordLiteral
   exact (prod_erase_mul _ _ (mem_univ a)).symm
 rw [W,map_mul,literal_center_one_rest f I a s u]
 change wordLiteral f s u (univ.erase a)*literalCenterSet N {f a} (X (f a,u a,u (s a)))=_
 rw [literal_center_one_X]
 by_cases H:u a=u (s a)
 · simp [entry,H,centerCutTerm];ring
 · simp [entry,H,centerCutTerm]
theorem actual_literal_center_one(hN:0<N)(f:Fin n→F)(I:Function.Injective f)(a:Fin n)(s:P n):
 literalCenterSet N {f a} (traceLiteral (N:=N) f s)=if s a=a then 0 else traceLiteral f s-C ((N:ℂ)⁻¹)*traceLiteral f (centerCutPerm a s):=by
 have W:literalCenterSet N {f a} (traceLiteral (N:=N) f s)=traceLiteral f s-C ((N:ℂ)⁻¹)*∑u:Coloring N n,centerCutTerm f a s u:=by
   unfold traceLiteral;rw [map_sum];simp_rw [actual_center_one_word f I a s,sum_sub_distrib,←mul_sum]
 rw [W]
 by_cases H:s a=a
 · rw [if_pos H,actual_center_fixed_cut hN f a s H,←mul_assoc]
   have Z:(C ((N:ℂ)⁻¹):PolyF F N)*(N:PolyF F N)=1:=by rw [←map_natCast C N,←map_mul,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),map_one]
   rw [Z,one_mul,sub_self]
 · rw [if_neg H,actual_center_nonfixed_cut f a s H]
lemma literal_center_empty:literalCenterSet (F:=F) N ∅=AlgHom.id ℂ (PolyF F N):=by
 ext e;simp [literalCenterSet]
lemma literal_center_insert(A:Finset F)(f:F)(hf:f∉A):
 literalCenterSet N (insert f A)=(literalCenterSet N {f}).comp (literalCenterSet N A):=by
 ext e
 simp only [literalCenterSet,aeval_X,AlgHom.comp_apply,mem_insert]
 by_cases E:e.1=f
 · have J:e.1∉A:=by simpa [E] using hf
   simp [E,J,hf]
 · by_cases B:e.1∈A
   · by_cases D:e.2.1=e.2.2
     · simp [E,B,D,centerDiagonal]
     · simp [E,B,D]
   · simp [E,B]
#print axioms actual_literal_center_one
#print axioms literal_center_insert
end AdS5CFT4.Protected.MultiFlavorJM
