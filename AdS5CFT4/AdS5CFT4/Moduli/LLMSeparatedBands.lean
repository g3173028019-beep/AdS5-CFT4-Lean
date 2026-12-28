import AdS5CFT4.Moduli.LLMEdgeResponses
import Mathlib.Algebra.BigOperators.Intervals
/-! Winding-k probes see only the top k and bottom k orbitals of any
thick annulus, with opposite orientations. For arbitrary separated
families these responses add; if the gaps are thinner than k the exact
global Pauli veto, not this edge approximation, must be used. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Finset Filter
open scoped BigOperators Topology
def layer(x k:ℕ):ℝ:=∑r∈range k,upWeight (x-k+r) k
theorem band_up {a b k:ℕ}(w:a+k≤b):
    plusStrength (Ico a b) k=layer b k:=by
  have eq:(Ico a b).filter (fun n↦n+k∉Ico a b)=Ico (b-k) b:=by ext n;simp [Finset.mem_Ico];omega
  unfold plusStrength layer
  have z:(∑n∈Ico a b,if n+k∈Ico a b then 0 else upWeight n k) =
      ∑n∈(Ico a b).filter (fun n↦n+k∉Ico a b),upWeight n k:=by
    rw [sum_filter];apply sum_congr rfl;intro n _;by_cases p:n+k∈Ico a b <;>simp [p]
  rw [z,eq,sum_Ico_eq_sum_range,show b-(b-k)=k by omega]

theorem band_down {a b k:ℕ}(w:a+k≤b)(above:k≤a):
    minusStrength (Ico a b) k=layer a k:=by
  have eq:(Ico a b).filter (fun n↦k≤n ∧ n-k∉Ico a b)=Ico a (a+k):=by ext n;simp [Finset.mem_Ico];omega
  unfold minusStrength layer;rw [←sum_filter,eq,sum_Ico_eq_sum_range];simp only [Nat.add_sub_cancel_left]
  apply sum_congr rfl;intro j _;congr 1;omega
theorem disk_down(b k:ℕ):minusStrength (Ico 0 b) k=0:=by
  unfold minusStrength;apply sum_eq_zero;intro n hn;rw [if_neg];simp only [mem_Ico] at hn ⊢;omega
def separated (S T:Finset ℕ)(k:ℕ):Prop:=Disjoint S T ∧ (∀n∈S,n+k∉T) ∧ (∀n∈T,n+k∉S)
theorem union_up {S T:Finset ℕ}{k:ℕ}(h:separated S T k):
    plusStrength (S∪T) k=plusStrength S k+plusStrength T k:=by
  unfold plusStrength;rw [sum_union h.1];congr 1 <;>apply sum_congr rfl
  · intro n hn;simp [h.2.1 n hn]
  · intro n hn;simp [h.2.2 n hn]
theorem union_down {S T:Finset ℕ}{k:ℕ}(h:separated S T k):
    minusStrength (S∪T) k=minusStrength S k+minusStrength T k:=by
  unfold minusStrength;rw [sum_union h.1];congr 1 <;>apply sum_congr rfl
  · intro n hn;by_cases le:k≤n
    · have nq:n-k∉T:=by intro p;have v:=h.2.2 (n-k) p;rw [Nat.sub_add_cancel le] at v;exact v hn
      simp [nq]
    · simp [le]
  · intro n hn;by_cases le:k≤n
    · have nq:n-k∉S:=by intro p;have v:=h.2.1 (n-k) p;rw [Nat.sub_add_cancel le] at v;exact v hn
      simp [nq]
    · simp [le]

theorem separated_intervals {a b c d k:ℕ}(gap:b+k≤c):
    separated (Ico a b) (Ico c d) k:=by
  refine ⟨Finset.disjoint_left.mpr ?_,?_,?_⟩ <;>intro n h e <;>simp only [mem_Ico] at h e <;>omega
theorem union_set {ι:Type*} [DecidableEq ι] (I:Finset ι)(S:ι→Finset ℕ)(d:ℕ)
    (h:∀i∈I,∀j∈I,i≠j→separated (S i) (S j) d):
    plusStrength (I.biUnion S) d=∑i∈I,plusStrength (S i) d ∧
    minusStrength (I.biUnion S) d=∑i∈I,minusStrength (S i) d:=by
  classical
  induction I using Finset.induction_on with
  | empty=>simp [plusStrength,minusStrength]
  | @insert i I hi ih=>
    have rest:=ih (fun j hj k hk ne↦h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) ne)
    have p(j:ι)(hj:j∈I):separated (S i) (S j) d:=
      h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun e↦hi (e ▸ hj))
    have whole:separated (S i) (I.biUnion S) d:=by
      constructor
      · apply Finset.disjoint_left.mpr;intro n ni nr
        obtain ⟨j,hj,nj⟩:=mem_biUnion.mp nr;exact Finset.disjoint_left.mp (p j hj).1 ni nj
      constructor
      · intro n hn e;obtain ⟨j,hj,el⟩:=mem_biUnion.mp e;exact (p j hj).2.1 n hn el
      · intro n hn;obtain ⟨j,hj,el⟩:=mem_biUnion.mp hn;exact (p j hj).2.2 n el
    simp [biUnion_insert,hi,union_up whole,union_down whole,rest.1,rest.2]
#print axioms union_set
end AdS5CFT4.Moduli.LLM.Edge
