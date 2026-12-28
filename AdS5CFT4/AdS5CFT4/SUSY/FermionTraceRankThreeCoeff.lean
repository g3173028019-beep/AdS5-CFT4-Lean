import AdS5CFT4.SUSY.FermionTraceRankThreeRead
/-! Compute the exact eight-contraction coefficient of the
original two cyclic color paths, with a small decidable integer
computation per initial cubic index triple. -/
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace BigOperators

def fold3 (f:Fin 3→ℤ):ℤ:=f 0+f 1+f 2
lemma sum3_fold(f:Fin 3→ℤ):(∑i:Fin 3,f i)=fold3 f:=by rw [Fin.sum_univ_three,fold3]

def cubicSlice(i j k:Fin 3):ℤ:=fold3 fun a=>fold3 fun b=>fold3 fun c=>fold3 fun d=>fold3 fun e=>
    actualReadSign rank3Probe (cycle3 i j k++cycle5 a b c d e)
lemma rank3Coeff_fold:rank3Coeff=fold3 (fun i=>fold3 fun j=>fold3 fun k=>cubicSlice i j k):=by
  unfold rank3Coeff cycle35Coeff cubicSlice
  simp only [sum3_fold]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem cubicSlice_actual(i j k:Fin 3):cubicSlice i j k=
    if i=j∧j=k then 0 else
      if i=2∧j=2 ∨ j=2∧k=2 ∨ k=2∧i=2 then 0 else
        if (i=2 ∨ j=2 ∨ k=2) ∧ (i=j ∨ j=k ∨ k=i) then 10 else 5 :=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>decide

theorem actual_rank3Coeff:rank3Coeff=120:=by
  rw [rank3Coeff_fold]
  simp only [fold3,cubicSlice_actual]
  decide

#print axioms cubicSlice_actual
#print axioms actual_rank3Coeff
end AdS5CFT4.SUSY.FermionD2
