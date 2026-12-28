import AdS5CFT4.Localization.CondensationSlabCells
import AdS5CFT4.Localization.TensorTorusHodge4
/-! # Actual oriented cell correspondence for the torus condensation wall
The relative two-form class is the coefficient on an edge × interval.
It corresponds to the complementary oriented two-face in the spatial
T³. Each positively oriented coordinate loop has unit intersection
with its dual surface and zero with the other two surfaces. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
def edgeCell(i:Fin 3):Cell 1:=⟨{i},by simp [cells]⟩
def surfaceCell(i:Fin 3):Cell 2:=
    ⟨(univ:Finset (Fin 3)).erase i,by simp [cells,card_erase_of_mem]⟩
theorem edge_bijective:Function.Bijective edgeCell:=by
  constructor
  · intro i j H
    have Q:=congrArg Subtype.val H
    simpa [edgeCell] using Q
  · intro S
    have H:S.val.card=1:=(mem_powersetCard.mp S.property).2
    obtain ⟨i,J⟩:=Finset.card_eq_one.mp H
    exact ⟨i,Subtype.ext (by simpa [edgeCell] using J.symm)⟩
theorem surface_bijective:Function.Bijective surfaceCell:=by
  constructor
  · intro i j H
    have E:=congrArg Subtype.val H
    have J:(univ:Finset (Fin 3)).erase i=(univ:Finset (Fin 3)).erase j:=E
    by_contra NE
    have K:i∈(univ:Finset (Fin 3)).erase j:=mem_erase.mpr ⟨NE,mem_univ _⟩
    rw [←J] at K
    exact notMem_erase i univ K
  · intro S
    have H:S.val.card=2:=(mem_powersetCard.mp S.property).2
    have Q:((univ:Finset (Fin 3))\S.val).card=1:=by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,H];decide
    obtain ⟨i,J⟩:=Finset.card_eq_one.mp Q
    refine ⟨i,Subtype.ext ?_⟩
    ext j
    have K: j∈(univ:Finset (Fin 3))\S.val↔j=i:=by rw [J,mem_singleton]
    simp [mem_sdiff] at K
    simp [surfaceCell]
    tauto
def edgeEquiv:Fin 3≃Cell 1:=Equiv.ofBijective edgeCell edge_bijective
def surfaceEquiv:Fin 3≃Cell 2:=Equiv.ofBijective surfaceCell surface_bijective
def surfacePair(j:Fin 3):Fin 2→Fin 3:=(![![1,2],![2,0],![0,1]]:Fin 3→Fin 2→Fin 3) j
def intersection(i j:Fin 3):ℤ:=TensorTorus.wordSign (Fin.append (![i]:Fin 1→Fin 3) (surfacePair j))
theorem actual_intersection:∀ i j,intersection i j=(if i=j then 1 else 0):=by decide
theorem face_pair_axes(j:Fin 3):({surfacePair j 0,surfacePair j 1}:Finset (Fin 3))=(surfaceCell j).val:=by
  fin_cases j <;>decide
variable {N:ℕ} [NeZero N]
abbrev Flux3(N:ℕ):=Fin 3→ZMod N
def cochainEquiv:RelCochain N 2≃Flux3 N where
  toFun B i:=B (edgeEquiv i)
  invFun a s:=a (edgeEquiv.symm s)
  left_inv B:=by funext s;exact congrArg B (edgeEquiv.apply_symm_apply s)
  right_inv a:=by funext i;exact congrArg a (edgeEquiv.symm_apply_apply i)
def surfaceLabels(a:Flux3 N):Cell 2→ZMod N:=fun S↦a (surfaceEquiv.symm S)
def pairing3(q a:Flux3 N):ZMod N:=
    ∑i:Fin 3,∑j:Fin 3,(intersection i j:ZMod N)*q i*a j
theorem intersection_pairing(q a:Flux3 N):pairing3 q a=∑i:Fin 3,q i*a i:=by
  unfold pairing3
  simp_rw [actual_intersection]
  simp [ite_mul]
#print axioms edge_bijective
#print axioms surface_bijective
#print axioms actual_intersection
#print axioms intersection_pairing
end AdS5CFT4.Localization.CondensationSlab
