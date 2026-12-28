import Mathlib.Order.Interval.Finset.Nat

/-! Actual vacuum-block placement in the parent cyclic
two-distinct-impurity word rooted at X. Position 0 is X,
position l+1 is Y, and every other site is Z. A contiguous
pure-Z detached cycle cannot wrap across X, nor cross Y.
Determine its exact start interval and count, retaining
the endpoint +1 factors rather than only the continuum
count. -/
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset

def parentLetter(l i:ℕ):Fin 3:=if i=0 then 1 else if i=l+1 then 2 else 0

def circularVac(J l K start:ℕ):Prop:=
  0 < K ∧ start<J+2 ∧
    ∀r:ℕ,r<K→parentLetter l ((start+r)%(J+2))=0

theorem letter_Z_iff(l i:ℕ):parentLetter l i=0↔i≠0 ∧ i≠l+1:=by
  unfold parentLetter
  split_ifs <;>simp_all

theorem no_vacuum_wrap {J l K start:ℕ}(H:circularVac J l K start):start+K ≤ J+2:=by
  have S:=H.2.1
  have P:=H.1
  by_contra N
  have R:J+2-start<K:=by omega
  have W:=H.2.2 (J+2-start) R
  rw [show start+(J+2-start)=J+2 by omega,Nat.mod_self] at W
  simp [parentLetter] at W

theorem valid_vacuum_intervals {J l K start:ℕ}(P:0 < K):
    circularVac J l K start↔
      (1 ≤ start ∧ start+K ≤ l+1 ∧ start+K ≤ J+2) ∨
      (l+2 ≤ start ∧ start+K ≤ J+2):=by
  constructor
  · intro H
    have N:=no_vacuum_wrap H
    have V:=H.2.2 0 P
    rw [add_zero,Nat.mod_eq_of_lt H.2.1,letter_Z_iff] at V
    by_cases A:start ≤ l+1
    · left
      refine ⟨by omega,?_,N⟩
      by_contra E
      have T:l+1-start<K:=by omega
      have Q:=H.2.2 (l+1-start) T
      have W:l+1<J+2:=by omega
      rw [show start+(l+1-start)=l+1 by omega,Nat.mod_eq_of_lt W,letter_Z_iff] at Q
      exact Q.2 rfl
    · exact Or.inr ⟨by omega,N⟩
  · intro H
    have N:start+K ≤ J+2:=by rcases H with ⟨_,_,N⟩|⟨_,N⟩ <;>exact N
    refine ⟨P,by omega,?_⟩
    intro r R
    rw [Nat.mod_eq_of_lt (by omega:start+r<J+2),letter_Z_iff]
    rcases H with ⟨A,B,C⟩|⟨A,B⟩ <;>omega

/-- Daughter impurity separation k, with J=J₁+K.
A vacuum insertion in the first gap shifts l by K; in
the other gap it leaves l=k. The two orientations are
disjoint for a nonempty detached vacuum. -/
def firstStarts(J₁ k K:ℕ):Finset ℕ:=
  (range (J₁+K+2)).filter (fun s=>1 ≤ s ∧ s+K ≤ k+K+1)
def secondStarts(J₁ k K:ℕ):Finset ℕ:=
  (range (J₁+K+2)).filter (fun s=>k+2 ≤ s ∧ s+K ≤ J₁+K+2)

theorem first_starts_exact {J₁ k K:ℕ}(H:k ≤ J₁):
    firstStarts J₁ k K=Icc 1 (k+1):=by
  ext s
  simp only [firstStarts,mem_filter,mem_range,mem_Icc]
  omega

theorem second_starts_exact {J₁ k K:ℕ}(H:k ≤ J₁)(P:0 < K):
    secondStarts J₁ k K=Icc (k+2) (J₁+2):=by
  ext s
  simp only [secondStarts,mem_filter,mem_range,mem_Icc]
  omega

theorem first_starts_count {J₁ k K:ℕ}(H:k ≤ J₁):
    (firstStarts J₁ k K).card=k+1:=by
  rw [first_starts_exact H,Nat.card_Icc]
  omega

theorem second_starts_count {J₁ k K:ℕ}(H:k ≤ J₁)(P:0 < K):
    (secondStarts J₁ k K).card=J₁-k+1:=by
  rw [second_starts_exact H P,Nat.card_Icc]
  omega

theorem first_starts_vac {J₁ k K s:ℕ}(H:k ≤ J₁)(P:0 < K)(S:s∈firstStarts J₁ k K):
    circularVac (J₁+K) (k+K) K s:=by
  rw [first_starts_exact H,mem_Icc] at S
  rw [valid_vacuum_intervals P]
  exact Or.inl ⟨S.1,by omega,by omega⟩

theorem second_starts_vac {J₁ k K s:ℕ}(H:k ≤ J₁)(P:0 < K)(S:s∈secondStarts J₁ k K):
    circularVac (J₁+K) k K s:=by
  rw [second_starts_exact H P,mem_Icc] at S
  rw [valid_vacuum_intervals P]
  exact Or.inr ⟨S.1,by omega⟩

#print axioms valid_vacuum_intervals
#print axioms first_starts_count
#print axioms second_starts_count
end AdS5CFT4.Perturbative.BMNFreeSplit
