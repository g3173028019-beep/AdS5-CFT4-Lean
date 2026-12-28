import AdS5CFT4.Perturbative.TwistorSixTerm
/-! # The auxiliary affine Gale coordinate can always be chosen.
On the full regular off-diagonal cofactor domain, a finite set of
complex parameters must be excluded. This removes the auxiliary
patch assumption of the genuine six-term theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset
theorem choose_gale_coordinate (z:Six) (R:∀i j:Fin 6,i≠j→gale z i j≠0):
    ∃b:ℂ,∀i,gp z b i≠0:=by
  let bad:Finset ℂ:=univ.image (fun i:Fin 6=> -gale z 4 i/gale z 5 i)
  letI:Infinite ℂ:=Infinite.of_injective (fun n:ℕ=>(n:ℂ)) Nat.cast_injective
  obtain ⟨b,B⟩:=Infinite.exists_notMem_finset bad
  refine ⟨b,fun i E=>?_⟩
  unfold gp at E
  by_cases H:gale z 5 i=0
  · have F:gale z 4 i=0:=by simpa [H] using E
    by_cases K:(4:Fin 6)=i
    · subst i
      exact R 5 4 (by decide) H
    · exact R 4 i K F
  · have T:b= -gale z 4 i/gale z 5 i:=(eq_div_iff H).mpr (eq_neg_of_add_eq_zero_right E)
    exact B (mem_image.mpr ⟨i,mem_univ i,T.symm⟩)
theorem actual_six_term_regular {V:Type*}[AddCommGroup V][Module ℂ V]
    (z:Six) (R:∀i j:Fin 6,i≠j→gale z i j≠0) (χ:Fin 6→Fin 4→V):
    ∑i:Fin 6,(-1:ℂ)^i.val•fiveBracket (deleted z i) (deletedOdds χ i)=0:=by
  have P:(pivot z).det≠0:=by rw [←gale_pivot];exact R 4 5 (by decide)
  obtain ⟨b,S⟩:=choose_gale_coordinate z R
  exact actual_six_term_patch z b P S R χ
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_six_term_regular
