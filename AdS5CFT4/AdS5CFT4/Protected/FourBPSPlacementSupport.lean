import AdS5CFT4.Protected.FourBPSPlacementCoefficients
/-! Exact support of the actual selected four-Q descendant. Every
term in the original iterated coproduct has one placement for
each spin creation. Two illegal coincident same-chirality
placements have actual coefficient zero by the exterior Pauli
constraint. Hence no additional Fock words occur. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset

def raw1(i:Fin 4):WordOcc 4:=move true 0 i p0
def raw2(i j:Fin 4):WordOcc 4:=move true 1 j (raw1 i)
def raw3(i j k:Fin 4):WordOcc 4:=move false 0 k (raw2 i j)
def raw4(i j k l:Fin 4):WordOcc 4:=move false 1 l (raw3 i j k)

lemma illegal_left(i:Fin 4):siteCoeff i (raw1 i) true=0:=by
 apply site_coefficient_zero
 unfold raw1 move
 rw [Function.update_self]
 simp [qCoefficient,qAdvance,p0,zOcc]

lemma illegal_right(i j k:Fin 4):siteCoeff k (raw3 i j k) false=0:=by
 apply site_coefficient_zero
 unfold raw3 move
 rw [Function.update_self]
 simp [qCoefficient,qAdvance,signInt]

theorem actual_raw_coordinates(q:WordOcc 4):
 wordCoord q d4=
 ∑i:Fin 4,∑j:Fin 4,∑k:Fin 4,∑l:Fin 4,
   siteCoeff i p0 true*(siteCoeff j (raw1 i) true*(siteCoeff k (raw2 i j) false*
     (siteCoeff l (raw3 i j k) false*(if raw4 i j k l=q then 1 else 0)))):=by
 simp only [d4,d3,d2,d1,fourPrimary,original_word_basis,map_sum,map_smul,wordCoord_basis,smul_eq_mul]
 -- Multilinearity distributes each accumulated scalar across the next sum.
 simp_rw [mul_sum]
 rfl

theorem actual_support_subset:((wordBasis 4).repr d4).support⊆univ.image w4:=by
 intro q hq
 by_contra H
 have Z:wordCoord q d4=0:=by
   rw [actual_raw_coordinates]
   apply sum_eq_zero;intro i _
   apply sum_eq_zero;intro j _
   apply sum_eq_zero;intro k _
   apply sum_eq_zero;intro l _
   by_cases nL:i=j
   · subst j;rw [illegal_left];simp
   · by_cases nR:k=l
     · subst l;rw [illegal_right];simp
     · let c:Placement:=⟨⟨(i,j),nL⟩,⟨(k,l),nR⟩⟩
       have A:raw4 i j k l=w4 c:=rfl
       have N:raw4 i j k l≠q:=by
         intro e;apply H
         rw [←e,A]
         exact mem_image.mpr ⟨c,mem_univ _,rfl⟩
       rw [if_neg N]
       simp
 exact (Finsupp.mem_support_iff.mp hq) Z

theorem actual_support_exact:((wordBasis 4).repr d4).support=univ.image w4:=by
 apply le_antisymm actual_support_subset
 intro q hq
 obtain ⟨c,_,rfl⟩:=mem_image.mp hq
 apply Finsupp.mem_support_iff.mpr
 intro Z
 have A:=placement_unit c
 change Complex.normSq ((wordBasis 4).repr d4 (w4 c))=1 at A
 rw [Z,Complex.normSq_zero] at A
 norm_num at A

#print axioms actual_raw_coordinates
#print axioms actual_support_exact
end AdS5CFT4.Protected.FourBPS
