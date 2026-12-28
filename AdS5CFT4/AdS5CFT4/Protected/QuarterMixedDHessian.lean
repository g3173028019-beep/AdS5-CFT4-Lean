import AdS5CFT4.Protected.QuarterMixedThreeSlots
/-! The actual two X removals from the Konishi descendant
leave precisely two Y letters. This supplies the shared-slot
condition without assuming all mixed traces are independent. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative

theorem first_D(N:ℕ)(i j:Fin N):
 part false i j (Dpoly N)=
 (word [false,true,true]:Mat (Fin N) (P N)) i j+
 (word [true,true,false]:Mat (Fin N) (P N)) i j-
 2*(word [true,false,true]:Mat (Fin N) (P N)) i j:=by
 unfold Dpoly blockFour alternatingFour
 change pderiv (false,j,i) (obs [false,false,true,true]-obs [false,true,false,true])=_
 rw [map_sub]
 change part false i j (obs [false,false,true,true])-part false i j (obs [false,true,false,true])=_
 simp [part_obs,cuts,←word_append]
 ring

theorem actual_hessian_D(N:ℕ)(i j k l:Fin N):
 Hx (i,j) (k,l) (Dpoly N)=
 (if j=k then (word [true,true]:Mat (Fin N) (P N)) l i else 0)+
 (if l=i then (word [true,true]:Mat (Fin N) (P N)) j k else 0)-
 2*(letter true:Mat (Fin N) (P N)) j k*(letter true:Mat (Fin N) (P N)) l i:=by
 change part false l k (part false j i (Dpoly N))=_
 rw [first_D]
 have E(A B C:P N):part false l k (A+B-2*C)=part false l k A+part false l k B-2*part false l k C:=by
   unfold part
   rw [map_sub,map_add,show (2:P N)=MvPolynomial.C (2:ℂ) by rw [map_ofNat],pderiv_C_mul]
   try rw [map_ofNat]
 rw [E]
 simp only [part_word_entry,cuts]
 simp [word,Matrix.one_apply]
 ring

lemma true_letter_rename{N:ℕ}(i j:Fin N):
 rename (tagRight N) ((letter true:Mat (Fin N) (P N)) i j)=
 rename (tagLeft N) ((letter true:Mat (Fin N) (P N)) i j):=by
 simp only [letter,rename_X]
 rfl

lemma YY_rename{N:ℕ}(i j:Fin N):
 rename (tagRight N) ((word [true,true]:Mat (Fin N) (P N)) i j)=
 rename (tagLeft N) ((word [true,true]:Mat (Fin N) (P N)) i j):=by
 simp only [word,mul_one,Matrix.mul_apply,map_sum,map_mul,true_letter_rename]

theorem desc_hessian_shared{N:ℕ}(e f:Edge N):
 rename (tagRight N) (Hx e f (Dpoly N))=rename (tagLeft N) (Hx e f (Dpoly N)):=by
 rcases e with ⟨i,j⟩
 rcases f with ⟨k,l⟩
 rw [actual_hessian_D]
 by_cases H:j=k <;> by_cases J:l=i <;>
   simp [H,J,map_add,map_sub,map_mul,map_ofNat,YY_rename,true_letter_rename]

#print axioms actual_hessian_D
#print axioms desc_hessian_shared
end AdS5CFT4.Protected.QuarterMixed
