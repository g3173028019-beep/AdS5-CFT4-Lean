import AdS5CFT4.Localization.ClassicalMinusculeOrbits
/-! At every positive D-rank each chiral half-sign orbit has
exactly 2^(N−1) weights. Delete one sign; chirality fixes it uniquely.
This makes the actual orbit average's denominator explicit. -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic
lemma chirality_sum{N:ℕ}(σ:Fin N→Bool):
    chirality σ=(∑i:Fin N,if σ i=true then (1:ℕ) else 0)%2:=by
  unfold chirality
  rw [Finset.sum_boole]
  simp
lemma chirality_cons{N:ℕ}(b:Bool)(σ:Fin N→Bool):
    chirality (Fin.cons b σ)=((if b=true then 1 else 0)+chirality σ)%2:=by
  rw [chirality_sum,Fin.sum_univ_succ,chirality_sum]
  simp only [Fin.cons_zero,Fin.cons_succ]
  omega
def chooseHead{N:ℕ}(η:Bool)(σ:Fin N→Bool):Bool:=
  if chirality σ=(if η then 1 else 0) then false else true
lemma chirality_lt{N:ℕ}(σ:Fin N→Bool):chirality σ<2:=Nat.mod_lt _ (by decide)
lemma choose_correct{N:ℕ}(η:Bool)(σ:Fin N→Bool):
    chirality (Fin.cons (chooseHead η σ) σ)=(if η then 1 else 0):=by
  have T:=chirality_lt σ
  rw [chirality_cons]
  unfold chooseHead
  cases η <;>simp at * <;>split
  all_goals try simp at *
  all_goals omega
lemma choose_unique{N:ℕ}(η b:Bool)(σ:Fin N→Bool)
    (H:chirality (Fin.cons b σ)=(if η then 1 else 0)):
    chooseHead η σ=b:=by
  have T:=chirality_lt σ
  rw [chirality_cons] at H
  unfold chooseHead
  cases η <;>cases b <;>simp at * <;>omega
def spinEquiv(N:ℕ)(η:Bool):Spin (N:=N+1) η≃(Fin N→Bool) where
  toFun x := Fin.tail x.val
  invFun s := ⟨Fin.cons (chooseHead η s) s,choose_correct η s⟩
  left_inv x := by
    apply Subtype.ext
    have H:Fin.cons (x.val 0) (Fin.tail x.val)=x.val:=Fin.cons_self_tail _
    have H':chirality (Fin.cons (x.val 0) (Fin.tail x.val))=(if η then 1 else 0):=by rw [H];exact x.property
    change Fin.cons (chooseHead η (Fin.tail x.val)) (Fin.tail x.val)=x.val
    rw [choose_unique η (x.val 0) (Fin.tail x.val) H']
    exact H
  right_inv s := Fin.tail_cons _ _
theorem chiral_spin_count(N:ℕ)(η:Bool):Fintype.card (Spin (N:=N+1) η)=2^N:=by
  rw [Fintype.card_congr (spinEquiv N η),full_spin_count]
#print axioms chiral_spin_count
end AdS5CFT4.Localization.ClassicalMagnetic
