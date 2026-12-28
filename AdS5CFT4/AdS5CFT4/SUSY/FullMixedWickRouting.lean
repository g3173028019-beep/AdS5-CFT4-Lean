import AdS5CFT4.SUSY.FullMixedWickTuple
import Mathlib.GroupTheory.Perm.Fin

/-! Every ordered removal history is exactly a permutation.
The first selected target slot followed by an arbitrary
permutation of the remaining ordered slots provides the
bijection, including length zero and one. Genuine graded
crossing weights only depend on the physical flavor tuple,
not the color assignments. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def firstRoute {n:ℕ}(i:Fin (n+1))(p:Equiv.Perm (Fin n)):Equiv.Perm (Fin (n+1)):=
  Equiv.ofBijective (Fin.cases i (i.succAbove∘p)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro a b h
    induction a using Fin.cases <;>induction b using Fin.cases <;>aesop)

@[simp] lemma route_zero {n:ℕ}(i:Fin (n+1))(p:Equiv.Perm (Fin n)):
    firstRoute i p 0=i:=rfl
@[simp] lemma route_succ {n:ℕ}(i:Fin (n+1))(p:Equiv.Perm (Fin n))(j:Fin n):
    firstRoute i p j.succ=i.succAbove (p j):=rfl

def routeEquiv (n:ℕ):Fin (n+1)×Equiv.Perm (Fin n)≃Equiv.Perm (Fin (n+1)):=
  Equiv.ofBijective firstRoute.uncurry (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_,?_⟩
    · intro x y h
      rcases x with ⟨i,p⟩
      rcases y with ⟨j,q⟩
      have E:i=j:=by simpa [Function.uncurry] using DFunLike.congr_fun h 0
      subst j
      have P:p=q:=by
        apply Equiv.ext;intro k
        have C:=DFunLike.congr_fun h k.succ
        simpa [Function.uncurry] using C
      subst q
      rfl
    · rw [Nat.card_prod,Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin,Nat.factorial_succ])

/-- Recursive physical Koszul sign, keeping both flavor functions.
On a nonmatching flavor pair the coefficient will independently
vanish by the actual oscillator deltas. -/
def routeWeight {K L:ℕ}: (n:ℕ)→(Fin n→Label K L)→(Fin n→Label K L)→
    Equiv.Perm (Fin n)→ℂ
  | 0,_,_,_=>1
  | n+1,a,b,p=>
    let (i,q):=(routeEquiv n).symm p
    prefixWeight (a 0) b i*routeWeight n (a∘Fin.succ) (b∘i.succAbove) q

lemma routeWeight_step {K L n:ℕ}(a b:Fin (n+1)→Label K L)
    (i:Fin (n+1))(p:Equiv.Perm (Fin n)):
    routeWeight (n+1) a b (firstRoute i p)=
      prefixWeight (a 0) b i*routeWeight n (a∘Fin.succ) (b∘i.succAbove) p:=by
  change routeWeight (n+1) a b (routeEquiv n (i,p))=_
  rw [routeWeight,(routeEquiv n).symm_apply_apply]

theorem actual_Wick_perm {K L N:ℕ}(n:ℕ)(a b:Fin n→MMode K L N):
    gram (tupleState a) (tupleState b)=
      ∑p:Equiv.Perm (Fin n),routeWeight n (Prod.fst∘a) (Prod.fst∘b) p*
        ∏ i:Fin n,δ (a i) (b (p i)) :=by
  induction n with
  | zero =>
    change gram (vacuum K L N) (vacuum K L N)=_
    rw [vacuum_norm]
    simp [routeWeight]
  | succ n IH =>
    rw [actual_Wick_step,←Equiv.sum_comp (routeEquiv n)]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [IH,mul_sum]
    apply sum_congr rfl
    intro q _
    change _=routeWeight (n+1) (Prod.fst∘a) (Prod.fst∘b) (firstRoute i q)*
      ∏ j:Fin (n+1),δ (a j) (b (firstRoute i q j))
    rw [routeWeight_step,Fin.prod_univ_succ]
    simp only [route_zero,route_succ,Function.comp_apply,←Function.comp_assoc]
    ring

#print axioms routeEquiv
#print axioms actual_Wick_perm
end AdS5CFT4.SUSY.FullMixed
