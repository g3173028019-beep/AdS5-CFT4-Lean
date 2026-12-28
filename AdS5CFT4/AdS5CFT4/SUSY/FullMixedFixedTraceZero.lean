import AdS5CFT4.SUSY.FullMixedSingletonTrace
/-! Physical all-rank SU(N) trace quotient kills every one-cycle
tag exactly, including a one-cycle inside a mixed multi-trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

theorem fixed_cycle_zero {K L N m:ℕ} (hn:0<N) (a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))) (i:Fin (m+2)) (hi:π i=i):
    suPermTrace (N:=N) a π=0 := by
  let f:=fun c:Fin (m+2)→Fin N=>suWordState (List.ofFn fun j=>(a j,c j,c (π j)))
  have Z (c:Fin (m+2)→Fin N): (∑z:Fin N,f (Function.update c i z))=0:=by
    simp only [f,suWordState_tuple]
    apply tupleState_sum_zero _ i
    · intro j hj z w
      have H:π j≠i:=fun E=>hj (π.injective (E.trans hi.symm))
      simp only [Function.update_of_ne hj,Function.update_of_ne H]
    · simp only [hi,Function.update_self]
      exact pure_center_creator_zero hn (a i)
  have T:=exact_replace_sum i i f
  simp only [if_pos rfl,Z,sum_const_zero] at T
  have E:(N:ℂ) • (∑c,f c)=0 := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa only [ite_true,sum_const_zero] using T.symm
  have F:(N:ℂ)≠0:=by exact_mod_cast hn.ne'
  exact (smul_eq_zero.mp E).resolve_left F

theorem singleton_tag_kernel {K L N m:ℕ} (hn:0<N) (t:TraceTag K L m)
    (i:Fin (m+2)) (H:t.2 i=i):
    traceSynthesis (N:=N) (tagVector t.1 t.2)=0 := by
  rw [tagSynthesis]
  exact fixed_cycle_zero hn t.1 t.2 i H

#print axioms fixed_cycle_zero
#print axioms singleton_tag_kernel
end AdS5CFT4.SUSY.FullMixed
