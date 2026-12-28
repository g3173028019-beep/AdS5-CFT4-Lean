import AdS5CFT4.SUSY.RankHardAdjointLadder
import Mathlib.LinearAlgebra.Basis.Prod
/-! Complete finite-colour hard doublet basis on the kk block.
The pairwise CG change is invertible in the actual colour
ladder basis. No continuum angular multiplicity is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Module
open AdS5CFT4.Localization.N1StarFuzzyAlgebra
open AdS5CFT4.Localization.N1StarFuzzyBasis
abbrev AdjIndex(k:ℕ):=Sum (Index k) (Index k)
def adjFamily(k:ℕ):AdjIndex k→Mat k×Mat k:=Sum.elim
 (fun i=>if i.2.val=0 then topHi k i.1.val else middleHi k i.1.val (i.2.val-1))
 (fun i=>if i.2.val=2*i.1.val then bottomHi k i.1.val else middleLo k i.1.val i.2.val)
def modeSpan(k:ℕ):Submodule ℂ (Mat k×Mat k):=Submodule.span ℂ (Set.range (adjFamily k))
lemma top_mem{k:ℕ}(l:Fin k):topHi k l.val∈modeSpan k:=by
 apply Submodule.subset_span
 exact ⟨Sum.inl ⟨l,⟨0,by omega⟩⟩,by simp [adjFamily]⟩
lemma bot_mem{k:ℕ}(l:Fin k):bottomHi k l.val∈modeSpan k:=by
 apply Submodule.subset_span
 exact ⟨Sum.inr ⟨l,⟨2*l.val,by omega⟩⟩,by simp [adjFamily]⟩
lemma hi_mem{k:ℕ}(l:Fin k)(r:ℕ)(R:r<2*l.val):middleHi k l.val r∈modeSpan k:=by
 apply Submodule.subset_span
 refine ⟨Sum.inl ⟨l,⟨r+1,by omega⟩⟩,?_⟩
 simp [adjFamily]
lemma lo_mem{k:ℕ}(l:Fin k)(r:ℕ)(R:r<2*l.val):middleLo k l.val r∈modeSpan k:=by
 apply Submodule.subset_span
 refine ⟨Sum.inr ⟨l,⟨r,by omega⟩⟩,?_⟩
 simp [adjFamily,ne_of_lt R]
lemma denom(l:ℕ):(2*(l:ℂ)+1)≠0:=by
 exact_mod_cast (show 2*l+1≠0 by omega)
lemma unscale_mem{k l:ℕ}(v:Mat k×Mat k)
 (H:(2*(l:ℂ)+1)•v∈modeSpan k):v∈modeSpan k:=by
 have A:=(modeSpan k).smul_mem ((2*(l:ℂ)+1)⁻¹) H
 rwa [smul_smul,inv_mul_cancel₀ (denom l),one_smul] at A
lemma left_standard{k:ℕ}(l:Fin k)(r:Fin (2*l.val+1)):
 (ladder k l.val r.val,0)∈modeSpan k:=by
 by_cases Z:r.val=0
 · rw [Z]
   exact top_mem l
 · let j:=r.val-1
   have J:r.val=j+1:=by dsimp [j];omega
   have R:j<2*l.val:=by have H:=r.isLt;omega
   have A:=(modeSpan k).smul_mem (2*(l.val:ℂ)-j) (hi_mem l j R)
   have B:=(modeSpan k).smul_mem (j+1:ℂ) (lo_mem l j R)
   have C:=(modeSpan k).add_mem A B
   rw [(middle_inverse k l.val j).2,←J] at C
   apply unscale_mem (l:=l.val)
   simpa using C
lemma right_standard{k:ℕ}(l:Fin k)(r:Fin (2*l.val+1)):
 (0,ladder k l.val r.val)∈modeSpan k:=by
 by_cases Z:r.val=2*l.val
 · rw [Z]
   exact bot_mem l
 · have R:r.val<2*l.val:=by have H:=r.isLt;omega
   have H:=(modeSpan k).sub_mem (hi_mem l r.val R) (lo_mem l r.val R)
   rw [(middle_inverse k l.val r.val).1] at H
   apply unscale_mem (l:=l.val)
   simpa using H
theorem adj_span(k:ℕ):modeSpan k=⊤:=by
 let B:Basis (AdjIndex k) ℂ (Mat k×Mat k):=(harmonics k).prod (harmonics k)
 apply top_unique
 rw [←B.span_eq]
 apply Submodule.span_le.mpr
 rintro _ ⟨i,rfl⟩
 have F(j:Index k):harmonics k j=ladder k j.1.val j.2.val:=by
  unfold harmonics
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl
 rcases i with i|i
 · rw [show B=(harmonics k).prod (harmonics k) from rfl,Basis.prod_apply]
   change (harmonics k i,0)∈modeSpan k
   rw [F]
   exact left_standard i.1 i.2
 · rw [show B=(harmonics k).prod (harmonics k) from rfl,Basis.prod_apply]
   change (0,harmonics k i)∈modeSpan k
   rw [F]
   exact right_standard i.1 i.2
theorem adj_independent(k:ℕ):LinearIndependent ℂ (adjFamily k):=by
 let B:Basis (AdjIndex k) ℂ (Mat k×Mat k):=(harmonics k).prod (harmonics k)
 rw [linearIndependent_iff_injective_fintypeLinearCombination]
 apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (f:=Fintype.linearCombination ℂ (adjFamily k)) ?_).mpr
 · rw [←LinearMap.range_eq_top,Fintype.range_linearCombination]
   exact adj_span k
 · rw [Module.finrank_fintype_fun_eq_card]
   exact (Module.finrank_eq_card_basis B).symm
def hardAdjBasis(k:ℕ):Basis (AdjIndex k) ℂ (Mat k×Mat k):=
 Basis.mk (adj_independent k) (adj_span k).ge
theorem actual_basis_dot(k:ℕ)(i:AdjIndex k):
 actualDot k (hardAdjBasis k i)=
  (Sum.elim (fun j:Index k=>(j.1.val:ℂ))
    (fun j:Index k=>if j.2.val=2*j.1.val then (j.1.val:ℂ) else -(j.1.val:ℂ)-1) i)•
       hardAdjBasis k i:=by
 simp only [hardAdjBasis,Basis.coe_mk]
 rcases i with j|j
 · by_cases H:j.2=0
   · simpa [adjFamily,H] using top_dot k j.1.val
   · simpa [adjFamily,H] using middle_high_dot k j.1.val (j.2.val-1)
 · by_cases H:j.2.val=2*j.1.val
   · simpa [adjFamily,H] using bottom_dot k j.1.val
   · simpa [adjFamily,H] using middle_low_dot k j.1.val j.2.val
#print axioms adj_span
#print axioms adj_independent
#print axioms actual_basis_dot
end AdS5CFT4.SUSY.RankHard
