import AdS5CFT4.SUSY.RankHardAdjointBasis
import AdS5CFT4.SUSY.RankHardIntertwiner
/-! Actual finite colour adjoint hard mass spectrum and algebraic
mode counts. Real Hermitian slice is taken after the complexified
basis. These are background gauge-fixed entries, not asserted
as independent physical gauge-invariant particle operators. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Finset Module Matrix
open scoped Classical
open AdS5CFT4.Localization.N1StarFuzzyAlgebra
open AdS5CFT4.Localization.N1StarFuzzyBasis
def meanL{k:ℕ}:AdjIndex k→ℕ:=Sum.elim (fun i=>i.1.val) (fun i=>i.1.val)
def hiBranch{k:ℕ}:AdjIndex k→Prop:=Sum.elim (fun _=>True)
 (fun i=>i.2.val=2*i.1.val)
def adjMassVal{k:ℕ}(i:AdjIndex k):ℂ:=
 if hiBranch i then (meanL i:ℂ)*(meanL i-1:ℂ) else
 ((meanL i:ℂ)+1)*(meanL i+2:ℂ)
theorem actual_basis_mass(k:ℕ)(i:AdjIndex k):
 actualMass k (hardAdjBasis k i)=adjMassVal i • hardAdjBasis k i:=by
 have H:=actual_basis_dot k i
 have E:=mass_eigen up down weight weight_up weight_down up_down _ _ H
 change actualMass k (hardAdjBasis k i)=_ at E
 rcases i with j|j
 · simpa [adjMassVal,hiBranch,meanL] using E
 · by_cases J:j.2.val=2*j.1.val
   · simpa [adjMassVal,hiBranch,meanL,J] using E
   · simp [adjMassVal,hiBranch,meanL,J] at E ⊢
     rw [E]
     congr 1
     ring
abbrev degreeModes(l:ℕ):=Sum (Fin (2*l+1)) (Fin (2*l+1))
def degreeHi(l:ℕ):Finset (degreeModes l):=
 Finset.univ.filter (Sum.elim (fun _=>True) (fun r=>r.val=2*l))
def degreeLo(l:ℕ):Finset (degreeModes l):=Finset.univ\degreeHi l
theorem degreeHi_card(l:ℕ):(degreeHi l).card=2*l+2:=by
 have S:degreeHi l=
      (Finset.univ:Finset (Fin (2*l+1))).disjSum {⟨2*l,by omega⟩}:=by
  ext i
  rcases i with i|i
  · simp [degreeHi]
  · simp [degreeHi,Fin.ext_iff]
 rw [S,Finset.card_disjSum]
 simp
theorem degreeLo_card(l:ℕ):(degreeLo l).card=2*l:=by
 unfold degreeLo
 rw [Finset.card_sdiff,Finset.inter_univ,degreeHi_card]
 simp [degreeModes,Fintype.card_sum,Fintype.card_fin]
 omega
theorem twoDoublets_counts(l:ℕ):
 2*(degreeHi l).card=4*l+4 ∧ 2*(degreeLo l).card=4*l:=by
 rw [degreeHi_card,degreeLo_card]
 omega
theorem actual_mass4_recovered(k:ℕ)(v:Field (Mat k)):
 mass4 sourceT up down weight v=
 toOrig (join (actualMass k (top (fromOrig v))) (actualMass k (bot (fromOrig v)))):=by
 nth_rewrite 1 [←to_from v]
 rw [actual_mass4_intertwiner,actual_mass_split]
 rfl
#print axioms actual_basis_mass
#print axioms degreeHi_card
#print axioms degreeLo_card
#print axioms actual_mass4_recovered
end AdS5CFT4.SUSY.RankHard
