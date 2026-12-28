import AdS5CFT4.Localization.ChiralArbitraryNorm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Rev
/-! # Actual Schur Young hook selection with the canonical sign
For a Young diagram with rows in decreasing order, the physical
ordered fermion labels are i+λ_{N−1−i}. A second row of length
at least two gives two outside-sea particles. In the hook case
the sorted missing-hole occupation is a literal cyclic reordering
of the prior particle-hole wave; its sign is exactly (−1)^{leg}.
-/
noncomputable section
open Real Finset Function
namespace AdS5CFT4.Localization.ChiralArbitrary
open ChiralFermiEdge ChiralFermiNorm

def occupancy{N:ℕ}(Y:Fin N→ℕ)(i:Fin N):ℕ:=i.val+Y i.rev
theorem occupancy_strict{N:ℕ}(Y:Fin N→ℕ)(A:Antitone Y):StrictMono (occupancy Y):=by
  intro i j H
  have L:i.val<j.val:=H
  have R: j.rev ≤ i.rev :=Fin.rev_le_rev.mpr H.le
  have B:=A R
  unfold occupancy
  omega

theorem young_nonhook_zero(n:ℕ)(Y:Fin (n+2)→ℕ)(A:Antitone Y)
    (H:2≤Y 1)(t:ℝ):unitMixed (occupancy Y) t=0:=by
  let i:Fin (n+2):=⟨n,by omega⟩
  let j:Fin (n+2):=Fin.last (n+1)
  have NE:i≠j:=by intro e;have E:=congrArg Fin.val e;dsimp [i,j] at E;omega
  have I:i.rev=1:=by apply Fin.ext; simp [i,Fin.rev]
  have J:j.rev=0:=Fin.rev_last _
  have B:Y 1≤Y 0:=A (Fin.zero_le _)
  apply normalized_nonhook (occupancy Y) NE _ _ t
  · unfold occupancy
    rw [I]
    change n+2≤n+Y 1
    omega
  · unfold occupancy
    rw [J]
    change n+2≤n+1+Y 0
    omega

def hookPerm{n:ℕ}(j:Fin (n+1)):Equiv.Perm (Fin (n+1)):=
  (Fin.revPerm.trans (Fin.cycleRange j.rev).symm).trans Fin.revPerm.symm

theorem hookPerm_low{n:ℕ}(j:Fin (n+1))(i:Fin n):
    hookPerm j i.castSucc=j.succAbove i:=by
  change ((Fin.cycleRange j.rev).symm i.castSucc.rev).rev=j.succAbove i
  rw [Fin.rev_castSucc]
  have H:(Fin.cycleRange j.rev).symm i.rev.succ=j.rev.succAbove i.rev:=by
    apply (Fin.cycleRange j.rev).injective
    rw [Equiv.apply_symm_apply,Fin.cycleRange_succAbove]
  rw [H,←Fin.succAbove_rev_right j i.rev,Fin.rev_rev]

theorem hookPerm_last{n:ℕ}(j:Fin (n+1)):hookPerm j (Fin.last n)=j:=by
  change ((Fin.cycleRange j.rev).symm (Fin.last n).rev).rev=j
  rw [Fin.rev_last]
  have H:(Fin.cycleRange j.rev).symm 0=j.rev:=by
    apply (Fin.cycleRange j.rev).injective
    rw [Equiv.apply_symm_apply,Fin.cycleRange_self]
  rw [H,Fin.rev_rev]

theorem hookPerm_sign{n:ℕ}(j:Fin (n+1)):eps (hookPerm j)=(-1:ℝ)^j.rev.val:=by
  unfold hookPerm
  change ((Equiv.Perm.sign ((Fin.revPerm.trans (Fin.cycleRange j.rev).symm).trans Fin.revPerm.symm):ℤ):ℝ)=_
  rw [Equiv.Perm.sign_trans_trans_symm,Equiv.Perm.sign_symm,Fin.sign_cycleRange]
  norm_num

def hookDiagram{n:ℕ}(j:Fin (n+1))(L:ℕ)(i:Fin (n+1)):ℕ:=
  if i=0 then L else if i≤j.rev then 1 else 0
def hookCharge{n:ℕ}(j:Fin (n+1))(L:ℕ):ℕ:=L+j.rev.val

theorem hook_diagram_antitone{n:ℕ}(j:Fin (n+1)){L:ℕ}(H:0 < L):Antitone (hookDiagram j L):=by
  intro i k F
  unfold hookDiagram
  by_cases K:k=0
  · subst k
    have E:i=0:=le_antisymm F (Fin.zero_le _)
    simp [E]
  · by_cases I:i=0
    · subst i;simp [K];split_ifs <;>omega
    · simp only [if_neg I,if_neg K]
      by_cases B:k≤j.rev
      · simp [B,F.trans B]
      · simp [B]

theorem hook_occupancy{n:ℕ}(j:Fin (n+1))(L:ℕ):
    occupancy (hookDiagram j L)=level j (hookCharge j L) ∘ hookPerm j:=by
  funext i
  refine Fin.lastCases ?_ (fun k↦?_) i
  · change n+hookDiagram j L (Fin.last n).rev=level j (hookCharge j L) (hookPerm j (Fin.last n))
    rw [Fin.rev_last,hookPerm_last]
    simp only [hookDiagram,ite_true,level,hookCharge]
    have H:=Fin.add_rev_cast j
    omega
  · change k.val+hookDiagram j L k.castSucc.rev=level j (hookCharge j L) (hookPerm j k.castSucc)
    rw [hookPerm_low,level,if_neg (Fin.succAbove_ne _ _)]
    have Z:k.castSucc.rev≠0:=by rw [Fin.rev_castSucc];exact Fin.succ_ne_zero _
    unfold hookDiagram
    rw [if_neg Z]
    by_cases B:k.castSucc<j
    · have C:¬k.castSucc.rev≤j.rev:=not_le_of_gt (Fin.rev_lt_rev.mpr B)
      rw [if_neg C,Fin.succAbove_of_castSucc_lt j k B]
      simp
    · have C:k.castSucc.rev≤j.rev:=Fin.rev_le_rev.mpr (le_of_not_gt B)
      rw [if_pos C,Fin.succAbove_of_le_castSucc j k (le_of_not_gt B)]
      simp

theorem exact_young_hook{n:ℕ}(j:Fin (n+1)){L:ℕ}(H:0 < L)(t:ℝ):
    unitMixed (occupancy (hookDiagram j L)) t=
      (-1:ℝ)^j.rev.val*exp (t^2/2)*t^(hookCharge j L)*ChiralExcitedGram.assoc j (hookCharge j L) (t^2)/
      ((n+1:ℝ)*sqrt (rising j (hookCharge j L))) :=by
  have A:=Fin.add_rev_cast j
  have B:n+1≤j.val+hookCharge j L:=by unfold hookCharge;omega
  rw [hook_occupancy,normalized_hook _ j _ B,hookPerm_sign]
  push_cast
  rfl
#print axioms occupancy_strict
#print axioms young_nonhook_zero
#print axioms hookPerm_sign
#print axioms exact_young_hook
end AdS5CFT4.Localization.ChiralArbitrary
