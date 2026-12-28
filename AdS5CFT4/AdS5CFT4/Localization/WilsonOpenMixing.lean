import Mathlib
/-! The actual lower-multitrace subtraction in Giombi–Komatsu
arXiv:1811.02369 §6.2 Eq.(6.18–19). Their leading normalized
bulk-defect overlaps / Gram-Schmidt rule are physical inputs.
Do not replace by an arbitrary fitted polynomial: evaluate its
finite sum over actual lower total charges ℓ+j<L with j≥1 and
even L−ℓ−j. The double sum is binom(L+2,5), so the unmixed
one-trace correction binom(L+3,5) reduces to binom(L+2,4).
This endpoint is independent from the actual open-word Wick
color loops. -/
noncomputable section
open Finset Nat
namespace AdS5CFT4.Localization.WilsonOpenMixing

def sumSq(n:ℕ):ℕ:=∑k∈range n,(k+1)^2
def layer(n:ℕ):ℕ:=∑k∈range n,(n-k)*(k+1)^2
def total(L:ℕ):ℕ:=∑n∈range L,if (L-n)%2=0 then layer n else 0
lemma square_choose(n:ℕ):(n+1)^2=choose (n+2) 2+choose (n+1) 2:=by
  induction n with
  | zero=>decide
  | succ n IH=>
    have A:=choose_succ_succ' (n+2) 1
    have B:=choose_succ_succ' (n+1) 1
    simp only [choose_one_right] at A B
    nlinarith only [IH,A,B]
theorem sumSq_choose(n:ℕ):sumSq n=choose (n+2) 3+choose (n+1) 3:=by
  induction n with
  | zero=>decide
  | succ n IH=>
    rw [sumSq,sum_range_succ,←sumSq,IH,square_choose]
    have A:=choose_succ_succ' (n+2) 2
    have B:=choose_succ_succ' (n+1) 2
    simp only [Nat.add_assoc, Nat.reduceAdd] at A B ⊢
    omega
lemma layer_succ(n:ℕ):layer (n+1)=layer n+sumSq (n+1):=by
  unfold layer sumSq
  rw [sum_range_succ (f:=fun k↦(n+1-k)*(k+1)^2),sum_range_succ (f:=fun k↦(k+1)^2)]
  have H:(∑k∈range n,(n+1-k)*(k+1)^2)=
      (∑k∈range n,(n-k)*(k+1)^2)+(∑k∈range n,(k+1)^2):=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k K
    have E:n+1-k=n-k+1:=by have H:=mem_range.mp K;omega
    rw [E]
    ring
  rw [H,show n+1-n=1 by omega,one_mul]
  omega
theorem layer_choose(n:ℕ):layer n=choose (n+3) 4+choose (n+2) 4:=by
  induction n with
  | zero=>decide
  | succ n IH=>
    rw [layer_succ,IH,sumSq_choose]
    have A:=choose_succ_succ' (n+3) 3
    have B:=choose_succ_succ' (n+2) 3
    simp only [Nat.add_assoc, Nat.reduceAdd] at A B ⊢
    omega
lemma total_step(L:ℕ):total (L+2)=total L+layer L:=by
  unfold total
  rw [sum_range_succ,sum_range_succ]
  have A: (L+2-(L+1))%2≠0:=by omega
  have B: (L+2-L)%2=0:=by omega
  rw [if_neg A,if_pos B,add_zero]
  congr 1
  apply sum_congr rfl
  intro n N
  have C:(L+2-n)%2=(L-n)%2:=by have H:=mem_range.mp N;omega
  rw [C]
theorem total_choose(L:ℕ):total L=choose (L+2) 5:=by
  induction L using Nat.twoStepInduction with
  | zero=>decide
  | one=>decide
  | more n IH1 IH2=>
    rw [total_step,IH1,layer_choose]
    have A:=choose_succ_succ' (n+3) 4
    have B:=choose_succ_succ' (n+2) 4
    simp only [Nat.add_assoc, Nat.reduceAdd] at A B ⊢
    omega
theorem corrected(L:ℕ):choose (L+3) 5-total L=choose (L+2) 4:=by
  rw [total_choose,choose_succ_succ' (L+2) 4]
  change choose (L+2) 4+choose (L+2) 5-choose (L+2) 5=choose (L+2) 4
  omega

def originalPairs(L:ℕ):Finset (ℕ×ℕ):=
  ((range L)×ˢ(range L)).filter (fun p↦0<p.2 ∧ p.1+p.2<L ∧ (L-p.1-p.2)%2=0)
def layerPairs(L:ℕ):Finset (ℕ×ℕ):=
  ((range L)×ˢ(range L)).filter (fun p↦p.2<p.1 ∧ (L-p.1)%2=0)
def originalMix(L:ℕ):ℕ:=∑p∈originalPairs L,p.2*(p.1+1)^2
theorem original_reindex(L:ℕ):originalMix L=∑p∈layerPairs L,(p.1-p.2)*(p.2+1)^2:=by
  unfold originalMix
  apply sum_bij (fun p _↦(p.1+p.2,p.1))
  · intro p P
    rcases p with ⟨a,b⟩
    simp [originalPairs,layerPairs] at P ⊢
    rcases P with ⟨⟨A,B⟩,J,H,K⟩
    exact ⟨⟨H,A⟩,by omega,by omega⟩
  · intro p P q Q E
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [Prod.mk.injEq] at E
    exact Prod.ext E.2 (by omega)
  · intro p P
    rcases p with ⟨n,k⟩
    simp [layerPairs] at P
    rcases P with ⟨⟨N,K⟩,B,E⟩
    refine ⟨(k,n-k),?_,?_⟩
    · simp [originalPairs]
      exact ⟨⟨K,by omega⟩,by omega,by omega,by omega⟩
    · simp
      omega
  · intro p _
    rcases p with ⟨a,b⟩
    simp
theorem original_equals_total(L:ℕ):originalMix L=total L:=by
  rw [original_reindex,layerPairs,sum_filter,sum_product]
  unfold total
  apply sum_congr rfl
  intro n N
  have H:n<L:=mem_range.mp N
  by_cases P:(L-n)%2=0
  · simp only [P,and_true,ite_true,layer]
    rw [←sum_filter]
    congr 1
    ext k
    simp
    omega
  · simp [P]
theorem literal_original_sum(L:ℕ):originalMix L=choose (L+2) 5:=by
  rw [original_equals_total,total_choose]
theorem literal_correction(L:ℕ):choose (L+3) 5-originalMix L=choose (L+2) 4:=by
  rw [original_equals_total,corrected]
#print axioms literal_original_sum
#print axioms literal_correction
end AdS5CFT4.Localization.WilsonOpenMixing
