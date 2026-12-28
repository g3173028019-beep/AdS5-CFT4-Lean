import AdS5CFT4.SUSY.SingletonPhysicalGenerators
/-! Actual null-direction translation tower in the unrestricted
one-site Fock singleton. This fixes the factorial and all four
ordinary conformal-lowering actions before taking a tensor product;
it is not an abstract collinear polynomial representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
def colOcc(n:ℕ):BI→₀ℕ:=Finsupp.single (.inl (0:Fin 2)) n+Finsupp.single (.inr (0:Fin 2)) n
def colState(s:Finset (Fin 4))(n:ℕ):Fock:=basis (colOcc n,s)
lemma col_a(n:ℕ)(i:Fin 2):colOcc n (.inl i)=if i=0 then n else 0:=by
 fin_cases i <;>simp [colOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma col_b(n:ℕ)(j:Fin 2):colOcc n (.inr j)=if j=0 then n else 0:=by
 fin_cases j <;>simp [colOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma col_aTotal(n:ℕ):na (colOcc n)=n:=by simp [na,col_a]
lemma col_bTotal(n:ℕ):nb (colOcc n)=n:=by simp [nb,col_b]
theorem col_physical(s:Finset (Fin 4))(hs:s.card=2)(n:ℕ):physical (colState s n):=by
 unfold physical colState
 rw [central_read]
 have H:charge (colOcc n) s=0:=(charge_zero_iff _ _).2 (by simp [legal,col_aTotal,col_bTotal,hs])
 rw [H,zero_smul]
theorem col_energy(s:Finset (Fin 4))(n:ℕ):energy (colState s n)=(n+1:ℂ) • colState s n:=by
 unfold colState
 rw [energy_read]
 congr 1
 simp [dim,col_aTotal,col_bTotal]
 ring
theorem col_raise(s:Finset (Fin 4))(n:ℕ):P 0 0 (colState s n)=colState s (n+1):=by
 unfold colState
 rw [P_basis]
 congr 1
 apply Prod.ext
 · ext i
   rcases i with i|i <;>fin_cases i <;>
    simp [col_a,col_b,bStep,aStep,Finsupp.add_apply,Finsupp.single_apply] <;>omega
 · rfl
lemma col_remove(n:ℕ):colOcc n-aStep 0-bStep 0=colOcc (n-1):=by
 ext i
 rcases i with i|i <;>fin_cases i <;>
   simp [col_a,col_b,aStep,bStep,Finsupp.tsub_apply,Finsupp.single_apply]
theorem col_lower(s:Finset (Fin 4))(n:ℕ)(i j:Fin 2):
 K i j (colState s n)=if i=0∧j=0 then (n:ℂ)^2 • colState s (n-1) else 0:=by
 unfold colState K
 rw [Module.End.mul_apply,annih_basis,map_smul,annih_basis]
 by_cases hi:i=0
 · subst i
   by_cases hj:j=0
   · subst j
     rw [if_pos ⟨rfl,rfl⟩,smul_smul,col_a,if_pos rfl]
     have H:(colOcc n-Finsupp.single (Sum.inl (0:Fin 2):BI) (1:ℕ)) (.inr (0:Fin 2))=n:=by
       simp [Finsupp.tsub_apply,col_b,Finsupp.single_apply]
     rw [H,←aStep,←bStep,col_remove,pow_two]
   · rw [if_neg (fun H=>hj H.2)]
     have H:(colOcc n-Finsupp.single (Sum.inl (0:Fin 2):BI) (1:ℕ)) (.inr j)=0:=by
       simp [Finsupp.tsub_apply,col_b,Finsupp.single_apply,hj]
     rw [H];simp
 · rw [if_neg (fun H=>hi H.1)]
   simp [col_a,hi]
theorem col_weight(s:Finset (Fin 4))(n:ℕ):gramWeight (colOcc n,s)=(n.factorial:ℝ)^2:=by
 unfold gramWeight
 rw [Fintype.prod_sum_type]
 simp [col_a,col_b,Fin.prod_univ_two,pow_two]
theorem col_gram(s:Finset (Fin 4))(n m:ℕ):
 gram (colState s n) (colState s m)=if n=m then ((n.factorial:ℂ)^2) else 0:=by
 unfold colState
 rw [gram_basis,col_weight]
 by_cases H:n=m
 · subst m;simp
 · have E:(colOcc n,s)≠(colOcc m,s):=by
     intro h
     apply H
     have Q:=congrArg (fun a:Occupation=>a.1 (.inl (0:Fin 2))) h
     simpa [col_a] using Q
   simp [E,H]
#print axioms col_physical
#print axioms col_energy
#print axioms col_raise
#print axioms col_lower
#print axioms col_gram
end AdS5CFT4.SUSY.Singleton
