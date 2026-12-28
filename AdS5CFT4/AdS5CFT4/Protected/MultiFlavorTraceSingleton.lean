import AdS5CFT4.Protected.MultiFlavorTraceCenteredBasis
/-! A fixed-point edge is literally an independent color sum of a
centered diagonal matrix entry. The other cycle edges cannot touch
its slot by bijectivity. Every singleton cycle therefore vanishes
after genuine trace subtraction. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def splitColor(i:Fin n):Fin N×({j:Fin n // j≠i}→Fin N)≃Coloring N n where
 toFun v j:=if h:j=i then v.1 else v.2 ⟨j,h⟩
 invFun u:=(u i,fun j=>u j.1)
 left_inv v:=by
   apply Prod.ext
   · simp
   · funext j;simp [j.property]
 right_inv u:=by
   funext j
   by_cases h:j=i
   · simp [h]
   · simp [h]

theorem singleton_zero(h:N≠0)(f:Fin n→F)(s:TraceType n)(i:Fin n)(H:s i=i):
 centeredTrace (N:=N) f s=0:=by
 apply MvPolynomial.funext
 intro x
 rw [actual_centered_eval,map_zero,←Equiv.sum_comp (splitColor (N:=N) i),
   Fintype.sum_prod_type,sum_comm]
 apply sum_eq_zero
 intro v _
 let B:=∏j∈univ.erase i,tracelessEntries x (edge f s (splitColor i (⟨0,by
   have hn:0<N:=Nat.pos_of_ne_zero h;exact hn⟩,v)) j)
 have R(a:Fin N):
   (∏j:Fin n,tracelessEntries x (edge f s (splitColor i (a,v)) j))=
     B*tracelessEntries x (f i,(a,a)):=by
   rw [←prod_erase_mul _ _ (mem_univ i)]
   congr 1
   · unfold B
     apply prod_congr rfl
     intro j hj
     have J:j≠i:=(mem_erase.mp hj).1
     have S:s j≠i:=fun E=>J (s.injective (E.trans H.symm))
     simp [edge,edgeWord,splitColor,J,S]
   · simp [edge,edgeWord,splitColor,H]
 simp_rw [R,←mul_sum,zero_trace h x (f i),mul_zero]

#print axioms singleton_zero
end AdS5CFT4.Protected.MultiFlavorTrace
