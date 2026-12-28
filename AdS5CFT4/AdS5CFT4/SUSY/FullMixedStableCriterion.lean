import AdS5CFT4.SUSY.FullMixedMeasuredWordSign
import AdS5CFT4.SUSY.FullMixedCleanWordNonzero
import AdS5CFT4.SUSY.FullMixedOrbitLine
/-! Exact survival test for any repeated bosonic/fermionic
alphabet in the stable finite-color physical trace dictionary.
The only remaining graph-level weight is a finite SUM OF
TRUE ODD PERMUTATION SIGNS over matching clean assignments.
It is not a postulated trace relation or an all-loop index. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open scoped Classical BigOperators

def signC (s:ℤˣ):ℂ:=if s=1 then 1 else -1
lemma signC_action {K L N:ℕ}(s:ℤˣ)(v:Mix K L N):signC s • v=s • v:=by
  rcases Int.units_eq_one_or s with E|E <;> simp [E,signC]

def wordSign {K L N:ℕ}(w v:Word K L N):ℤˣ:=
  if P:v.Perm w then sign (Classical.choose (actual_word_permutation w v P)) else 1

theorem wordSign_read {K L N:ℕ}(w v:Word K L N)(P:v.Perm w):
    wordState v=signC (wordSign w v) • wordState w:=by
  rw [signC_action,wordSign,dif_pos P]
  exact (Classical.choose_spec (actual_word_permutation w v P)).2

lemma wordSign_unique {K L N:ℕ}(w v:Word K L N)(P:v.Perm w)(H:wordState w≠0)
    (c:ℂ)(R:wordState v=c • wordState w):c=signC (wordSign w v):=by
  have T: (c-signC (wordSign w v)) • wordState w=0:=by
    rw [sub_smul,←R,←wordSign_read w v P,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp T).resolve_right H)

def embeddedWord {K L N m:ℕ}(h:m≤N)(a:Fin m→Label K L)(π τ:Equiv.Perm (Fin m)):Word K L N:=
  List.ofFn (colorWord a π (fixedColors h τ))

def stableCleanWeight {K L N m:ℕ}(h:m≤N)(a:Fin m→Label K L)(π:Equiv.Perm (Fin m)):ℂ:=
  ∑τ∈matchSet h a π a π,signC (wordSign (embeddedWord h a π 1) (embeddedWord h a π τ))

lemma embeddedWord_nonzero {K L N m:ℕ}(h:m≤N)(a:Fin m→Label K L)(π τ:Equiv.Perm (Fin m)):
    wordState (embeddedWord h a π τ)≠0:=by
  unfold embeddedWord
  apply distinct_tuple_nonzero
  intro i j E
  exact fixed_injective h τ (congrArg (fun p:MMode K L N=>p.2.1) E)

lemma read_signed_inventory {K L N m:ℕ}(h:m+2≤N)(a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2)))(D:∀i,π i≠i):
    inventoryMask (fixedInventory h a π) (offDiag (suPermTrace (N:=N) a π))=
      stableCleanWeight h a π • wordState (embeddedWord h a π 1):=by
  rw [read_fixed_inventory h a π a π D,stableCleanWeight,Finset.sum_smul]
  apply sum_congr rfl
  intro τ T
  have E:matchingInventory h a π a π (fixedColors h τ):=(mem_filter.mp T).2
  have P:(embeddedWord h a π τ).Perm (embeddedWord h a π 1):=List.perm_iff_count.mpr (congrFun E)
  exact wordSign_read _ _ P

theorem mixed_zero_at_all_ranks {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2)))(D:∀i,π i≠i)(W:stableCleanWeight h a π=0):
    suPermTrace (N:=M) a π=0:=by
  have CP:0<(matchSet h a π a π).card:=Finset.card_pos.mpr
    ⟨1,by unfold matchSet;rw [mem_filter];exact ⟨mem_univ _,rfl⟩⟩
  have CN:((matchSet h a π a π).card:ℂ)≠0:=by exact_mod_cast CP.ne'
  have R:=recover_fixed_inventory h hm a π a π D
  rw [read_signed_inventory h a π D,W,zero_smul,map_zero] at R
  exact (smul_eq_zero.mp R.symm).resolve_left CN

theorem mixed_stable_criterion {K L N m:ℕ}(h:m+2≤N)(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2))):
    suPermTrace (N:=N) a π≠0↔
      (∀i,π i≠i)∧stableCleanWeight h a π≠0:=by
  constructor
  · intro H
    have D:∀i,π i≠i:=fun i F=>H (fixed_cycle_zero (by omega) a π i F)
    exact ⟨D,fun W=>H (mixed_zero_at_all_ranks h (by omega) a π D W)⟩
  · rintro ⟨D,W⟩ Z
    have R:=read_signed_inventory h a π D
    rw [Z,map_zero,map_zero] at R
    exact (smul_ne_zero W (embeddedWord_nonzero h a π 1)) R.symm

#print axioms wordSign_unique
#print axioms read_signed_inventory
#print axioms mixed_zero_at_all_ranks
#print axioms mixed_stable_criterion
end AdS5CFT4.SUSY.FullMixed
