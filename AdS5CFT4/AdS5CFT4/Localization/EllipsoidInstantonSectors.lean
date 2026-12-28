import AdS5CFT4.Localization.EllipsoidInstantonRegular
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-! # All actual finite Young-diagram sectors at the tuned mass
For each fixed charge k, every downward-closed coloured Young
diagram of total size k has all row/column coordinates <k.
Thus enumerate the complete finite sector without assuming
cancellations between sectors. Every nonempty fixed point term
vanishes on the regular tuned branch, and the empty sector is 1;
the actual coefficient sum and its entire instanton generating
series are exactly 1. Degenerate equivariant rational values
require a separately defined meromorphic continuation.
-/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidInstantonSectors
open EllipsoidInstantonCorner EllipsoidInstantonRegular

def young(Y:Diagram):Prop:=∀p∈Y,∀r c:ℕ,r≤p.1→c≤p.2→(r,c)∈Y
def degree{N:ℕ}(Y:Fin N→Diagram):ℕ:=∑i,(Y i).card
def boxBound(k:ℕ):Finset Box:=(range k).product (range k)

theorem row_bound {Y:Diagram}(D:young Y){p:Box}(P:p∈Y):p.1<Y.card:=by
  have H:(range (p.1+1)).image (fun r:ℕ ↦(r,0))⊆Y:=by
    intro q Q
    obtain ⟨r,R,rfl⟩:=mem_image.mp Q
    exact D p P r 0 (by have :=mem_range.mp R;omega) (Nat.zero_le _)
  have C:=card_le_card H
  have L:Function.Injective (fun r:ℕ ↦((r,0):Box)):=fun x y E ↦congrArg Prod.fst E
  rw [card_image_of_injective _ L,card_range] at C
  omega

theorem col_bound {Y:Diagram}(D:young Y){p:Box}(P:p∈Y):p.2<Y.card:=by
  have H:(range (p.2+1)).image (fun c:ℕ ↦(0,c))⊆Y:=by
    intro q Q
    obtain ⟨r,R,rfl⟩:=mem_image.mp Q
    exact D p P 0 r (Nat.zero_le _) (by have :=mem_range.mp R;omega)
  have C:=card_le_card H
  have L:Function.Injective (fun c:ℕ ↦((0,c):Box)):=fun x y E ↦congrArg Prod.snd E
  rw [card_image_of_injective _ L,card_range] at C
  omega

def sector(N k:ℕ):Finset (Fin N→Diagram):=by
  classical
  exact (Fintype.piFinset (fun _:Fin N ↦(boxBound k).powerset)).filter
    (fun Y ↦degree Y=k ∧∀i,young (Y i))

theorem all_labels {N k:ℕ}(Y:Fin N→Diagram):
    Y∈sector N k↔degree Y=k ∧∀i,young (Y i):=by
  classical
  unfold sector
  rw [mem_filter]
  constructor
  · intro P
    exact P.2
  · intro P
    refine ⟨Fintype.mem_piFinset.mpr ?_,P⟩
    intro i
    apply mem_powerset.2
    intro p Q
    have K:(Y i).card≤k:=by
      rw [←P.1,degree]
      exact single_le_sum (f:=fun j:Fin N ↦(Y j).card) (fun _ _ ↦Nat.zero_le _) (mem_univ i)
    simp [boxBound,mem_product,mem_range,(row_bound (P.2 i) Q).trans_le K,(col_bound (P.2 i) Q).trans_le K]

theorem degree_zero {N:ℕ}(Y:Fin N→Diagram)(H:degree Y=0):Y=fun _ ↦∅:=by
  funext i
  have P:(Y i).card≤0:=by
    rw [←H,degree]
    exact single_le_sum (f:=fun j:Fin N ↦(Y j).card) (fun _ _ ↦Nat.zero_le _) (mem_univ i)
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero P)

theorem sector_zero(N:ℕ):sector N 0={fun _ ↦∅}:=by
  classical
  ext Y
  rw [all_labels,mem_singleton]
  constructor
  · intro P
    exact degree_zero Y P.1
  · intro P
    subst Y
    simp [degree,young]

theorem exists_nonempty {N:ℕ}(Y:Fin N→Diagram){k:ℕ}(K:0<k)(D:degree Y=k):
    ∃i,(Y i).Nonempty:=by
  by_contra H
  push_neg at H
  have P:Y=fun _ ↦∅:=by funext i;exact H i
  rw [P,degree] at D
  simp at D
  omega

def coefficient {N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ)(m:ℂ)(k:ℕ):ℂ:=
  ∑Y∈sector N k,fixedPoint a Y e1 e2 m

theorem coefficient_zero {N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ)(m:ℂ):
    coefficient a e1 e2 m 0=1:=by
  simp [coefficient,sector_zero,empty_weight]

theorem coefficient_positive {N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ){k:ℕ}(K:0<k):
    coefficient a e1 e2 (e1:ℂ) k=0 ∧coefficient a e1 e2 (e2:ℂ) k=0:=by
  constructor <;> unfold coefficient <;> apply sum_eq_zero
  · intro Y P
    exact (vanish a Y e1 e2 (exists_nonempty Y K ((all_labels Y).1 P).1)).1
  · intro Y P
    exact (vanish a Y e1 e2 (exists_nonempty Y K ((all_labels Y).1 P).1)).2

def instanton {N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ)(m q:ℂ):ℂ:=
  ∑' k:ℕ,q^k*coefficient a e1 e2 m k

theorem tuned_instanton {N:ℕ}(a:Fin N→ℝ)(b:ℝ)(q:ℂ):
    instanton a b (1/b) ((EllipsoidFiniteUpsilon.Q b:ℂ)/2+Complex.I*EllipsoidFiniteUpsilon.mass b) q=1:=by
  rw [EllipsoidFiniteUpsilon.tuned]
  unfold instanton
  rw [tsum_eq_single 0 (fun k K ↦?_)]
  · simp [coefficient_zero]
  · rw [(coefficient_positive a b (1/b) (Nat.pos_of_ne_zero K)).1,mul_zero]

#print axioms all_labels
#print axioms coefficient_positive
#print axioms tuned_instanton
end AdS5CFT4.Localization.EllipsoidInstantonSectors
