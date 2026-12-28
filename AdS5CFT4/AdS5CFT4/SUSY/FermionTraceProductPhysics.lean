import AdS5CFT4.SUSY.FermionTraceCyclePaths
import AdS5CFT4.SUSY.FermionDilatationDictionary
/-! True gauge, number and graded center derivations on actual
ordered words times arbitrary exterior states. The cubic-quintic
product is a genuine finite-color traceless singlet of degree 8,
hence the original nonplanar H has physical eigenvalue 16. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

lemma gauge_word_mul{N:ℕ}(i j:Fin N)(l:List (Color N))(v:Fock N):
    gauge i j (oddWordList l*v)=gauge i j (oddWordList l)*v+oddWordList l*gauge i j v:=by
  induction l with
  | nil=>simp [oddWordList,gauge_vac]
  | cons p l ih=>
    rcases p with ⟨a,b⟩
    simp only [oddWordList_cons]
    change gauge i j (mat N a b*oddWordList l*v)=_ 
    rw [mul_assoc,gauge_product,ih]
    change _=gauge i j (mat N a b*oddWordList l)*v+_
    rw [gauge_product]
    by_cases E:j=a <;>by_cases F:i=b <;>simp [E,F,mat,mul_assoc,mul_add,add_mul,sub_mul] <;>abel

lemma count_word_mul{N:ℕ}(l:List (Color N))(v:Fock N):
    count N (oddWordList l*v)=count N (oddWordList l)*v+oddWordList l*count N v:=by
  induction l with
  | nil=>simp [oddWordList,count_vac]
  | cons p l ih=>
    rcases p with ⟨a,b⟩
    simp only [oddWordList_cons]
    change count N (mat N a b*oddWordList l*v)=_
    rw [mul_assoc,count_product,ih]
    change _=count N (mat N a b*oddWordList l)*v+_
    rw [count_product,add_mul,mul_add]
    simp only [mat,mul_assoc]
    abel

lemma center_word_mul{N:ℕ}(l:List (Color N))(v:Fock N):
    centerRemove N (oddWordList l*v)=centerRemove N (oddWordList l)*v+
      ((-1:ℂ)^l.length) • (oddWordList l*centerRemove N v):=by
  induction l with
  | nil=>simp [oddWordList,center_vac]
  | cons p l ih=>
    rcases p with ⟨a,b⟩
    simp only [oddWordList_cons,List.length_cons]
    change centerRemove N (mat N a b*oddWordList l*v)=_
    rw [mul_assoc,center_product,ih]
    change _=centerRemove N (mat N a b*oddWordList l)*v+_
    rw [center_product,sub_mul,mul_add,mul_smul_comm,pow_succ,mul_neg,mul_one,neg_smul]
    by_cases E:a=b <;>simp [E,mat,mul_assoc] <;>abel

lemma gauge_cubic_mul{N:ℕ}(i j:Fin N)(v:Fock N):
    gauge i j (traceWord N 3*v)=gauge i j (traceWord N 3)*v+traceWord N 3*gauge i j v:=by
  rw [trace3_paths]
  simp only [Finset.sum_mul,map_sum,gauge_word_mul,Finset.sum_add_distrib]

lemma count_cubic_mul{N:ℕ}(v:Fock N):
    count N (traceWord N 3*v)=count N (traceWord N 3)*v+traceWord N 3*count N v:=by
  rw [trace3_paths]
  simp only [Finset.sum_mul,map_sum,count_word_mul,Finset.sum_add_distrib]

lemma center_cubic_mul{N:ℕ}(v:Fock N):
    centerRemove N (traceWord N 3*v)=centerRemove N (traceWord N 3)*v-traceWord N 3*centerRemove N v:=by
  rw [trace3_paths]
  simp only [Finset.sum_mul,map_sum,center_word_mul,cycle3,List.length_cons,List.length_nil]
  norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem actual_cubic_quintic_H{N:ℕ}(hN:0<N):
    H N (traceWord N 3*traceWord N 5)=(16:ℂ) • (traceWord N 3*traceWord N 5):=by
  suffices E:H N (traceWord N 3*traceWord N 5)=(2*(8:ℕ):ℂ) • (traceWord N 3*traceWord N 5) by norm_num at E;exact E
  apply all_traceless_singlets (L:=8) hN _
  · intro i j
    rw [gauge_cubic_mul,trace_gauge,trace_gauge,zero_mul,mul_zero,add_zero]
  · rw [center_cubic_mul,show centerRemove N (traceWord N 3)=0 from trace_center N 0,
      show centerRemove N (traceWord N 5)=0 from trace_center N 1,zero_mul,mul_zero,sub_zero]
  · rw [count_cubic_mul,trace_count,trace_count,smul_mul_assoc,mul_smul_comm]
    norm_num
    module

#print axioms gauge_cubic_mul
#print axioms center_cubic_mul
#print axioms actual_cubic_quintic_H
end AdS5CFT4.SUSY.FermionD2
