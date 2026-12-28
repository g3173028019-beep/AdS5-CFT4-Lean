import AdS5CFT4.Perturbative.SL2FullRTTDistinct

/-! Two auxiliary spaces over an actual (noncommutative) operator ring.
Tensor lifts are matrix multiplications, not commuting scalar entries. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex
abbrev Aux (A:Type*):=Matrix (Fin 2) (Fin 2) A
abbrev Both (A:Type*):=Matrix (Fin 2×Fin 2) (Fin 2×Fin 2) A

def lift1 {A:Type*}[Zero A](M:Aux A):Both A:=
    fun p q=>if p.2=q.2 then M p.1 q.1 else 0
def lift2 {A:Type*}[Zero A](M:Aux A):Both A:=
    fun p q=>if p.1=q.1 then M p.2 q.2 else 0

theorem lift1_one {A:Type*}[Zero A][One A]:lift1 (1:Aux A)=1:=by
  ext p q
  by_cases h:p.2=q.2 <;> by_cases g:p.1=q.1 <;>
    simp [lift1,Matrix.one_apply,Prod.ext_iff,h,g]

theorem lift2_one {A:Type*}[Zero A][One A]:lift2 (1:Aux A)=1:=by
  ext p q
  by_cases h:p.2=q.2 <;> by_cases g:p.1=q.1 <;>
    simp [lift2,Matrix.one_apply,Prod.ext_iff,h,g]

theorem lift1_mul {A:Type*}[Semiring A](M N:Aux A):
    lift1 (M*N)=lift1 M*lift1 N:=by
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases b <;> fin_cases d <;>
    simp [lift1,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lift2_mul {A:Type*}[Semiring A](M N:Aux A):
    lift2 (M*N)=lift2 M*lift2 N:=by
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases a <;> fin_cases c <;>
    simp [lift2,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lift12_apply {A:Type*}[Semiring A](M N:Aux A)(p q:Fin 2×Fin 2):
    (lift1 M*lift2 N) p q=M p.1 q.1*N p.2 q.2:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases b <;> fin_cases c <;>
    simp [lift1,lift2,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lift21_apply {A:Type*}[Semiring A](M N:Aux A)(p q:Fin 2×Fin 2):
    (lift2 N*lift1 M) p q=N p.2 q.2*M p.1 q.1:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases a <;> fin_cases d <;>
    simp [lift1,lift2,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lifts_commute {A:Type*}[Semiring A](M N:Aux A)
    (h:∀a b c d,Commute (M a b) (N c d)):Commute (lift1 M) (lift2 N):=by
  show lift1 M*lift2 N=lift2 N*lift1 M
  ext p q
  rw [lift12_apply,lift21_apply]
  exact (h _ _ _ _).eq

theorem actual_distinct_lifts {n:ℕ}{i j:Fin n}(h:i≠j)(u v:ℂ):
    Commute (lift1 (Lax i u)) (lift2 (Lax j v)):=
  lifts_commute _ _ (actual_Lax_distinct h u v)

#print axioms lift1_mul
#print axioms lift2_mul
#print axioms lift12_apply
#print axioms lift21_apply
#print axioms actual_distinct_lifts
end AdS5CFT4.Perturbative.SL2.FullRTT
