import AdS5CFT4.SUSY.FermionTraceCyclePaths
/-! Generic finite-color two-cycle readout avoiding concrete rank
unfolding in the proof. Its integer sum is computable separately. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

def cycle35Coeff{N:ℕ}(qs:List (Color N)):ℤ:=
  ∑i:Fin N,∑j:Fin N,∑k:Fin N,∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,∑e:Fin N,
    actualReadSign qs (cycle3 i j k++cycle5 a b c d e)

theorem actual_cycle35_read{N:ℕ}(qs:List (Color N))(h:qs.length=8):
    removalChain qs (traceWord N 3*traceWord N 5)=(cycle35Coeff qs:ℂ) • (1:Fock N):=by
  have E(i j k a b c d e:Fin N):
      removalChain qs (oddWordList (cycle3 i j k++cycle5 a b c d e))=
      (actualReadSign qs (cycle3 i j k++cycle5 a b c d e):ℂ) • (1:Fock N):=
    actual_ordered_read qs _ h
  rw [trace3_paths,trace5_paths]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [map_sum,oddWordList_append,E]
  simp only [cycle35Coeff,Int.cast_sum,Finset.sum_smul]

#print axioms actual_cycle35_read
end AdS5CFT4.SUSY.FermionD2
