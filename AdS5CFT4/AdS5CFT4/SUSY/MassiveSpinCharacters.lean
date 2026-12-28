import AdS5CFT4.SUSY.MassiveSpinExterior
/-! Measured torus weight multiplicities of the true four-mode
exterior algebra with the rest little-group action. For reading
spin labels we state explicitly the standard compact SU(2)
irreducible weight rule (2j,2j−2,...,−2j), multiplicity one,
and finite complete reducibility as a character decomposition.
The actual multiplicities and absence of any higher spin follow
from the independently measured true basis weights. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Finset
def weightCount(p:Bool)(w:ℤ):ℕ:=
 (univ.filter fun s:Finset (Fin 4)=>s.card%2=(if p then 1 else 0)∧occupationWeight s=w).card
theorem weight_range:∀s:Finset (Fin 4),-2≤occupationWeight s∧occupationWeight s≤2:=by decide
theorem even_weight_table:weightCount false 2=1∧weightCount false 1=0∧weightCount false 0=6∧
 weightCount false (-1)=0∧weightCount false (-2)=1:=by decide
theorem odd_weight_table:weightCount true 2=0∧weightCount true 1=4∧weightCount true 0=0∧
 weightCount true (-1)=4∧weightCount true (-2)=0:=by decide
theorem weightCount_high(p:Bool){w:ℤ}(h:2<w):weightCount p w=0:=by
 apply Finset.card_eq_zero.mpr
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro s hs
 have E:occupationWeight s=w:=(Finset.mem_filter.mp hs).2.2
 have B:occupationWeight s≤2:=(weight_range s).2
 omega
def irreducibleWeight(n:ℕ)(w:ℤ):ℕ:=
 if -(n:ℤ)≤w∧w≤(n:ℤ)∧((n:ℤ)-w)%2=0 then 1 else 0
lemma self_weight(n:ℕ):irreducibleWeight n (n:ℤ)=1:=by
 unfold irreducibleWeight
 have H:-(n:ℤ)≤(n:ℤ):=by omega
 simp [H]
structure CompactCharacter(p:Bool) where
 multiplicity:ℕ→₀ℕ
 read:∀w:ℤ,weightCount p w=∑n∈multiplicity.support,multiplicity n*irreducibleWeight n w
theorem no_higher(p:Bool)(D:CompactCharacter p)(n:ℕ)(h:2<n):D.multiplicity n=0:=by
 by_contra H
 have mem:n∈D.multiplicity.support:=Finsupp.mem_support_iff.mpr H
 have E:=D.read (n:ℤ)
 rw [weightCount_high p (by exact_mod_cast h)] at E
 have L:=Finset.single_le_sum
   (f:=fun j=>D.multiplicity j*irreducibleWeight j (n:ℤ))
   (fun j _=>Nat.zero_le _) mem
 rw [self_weight,mul_one,←E] at L
 exact H (Nat.eq_zero_of_le_zero L)
theorem finite_read(p:Bool)(D:CompactCharacter p)(w:ℤ):
 weightCount p w=D.multiplicity 0*irreducibleWeight 0 w+
   D.multiplicity 1*irreducibleWeight 1 w+D.multiplicity 2*irreducibleWeight 2 w:=by
 have K:D.multiplicity.support⊆Finset.range 3:=by
  intro j hj
  rw [Finset.mem_range]
  by_contra! H
  exact (Finsupp.mem_support_iff.mp hj) (no_higher p D j (by omega))
 have E:(∑j∈D.multiplicity.support,D.multiplicity j*irreducibleWeight j w)=
  ∑j∈Finset.range 3,D.multiplicity j*irreducibleWeight j w:=by
  apply Finset.sum_subset K
  intro j hj J
  rw [Finsupp.notMem_support_iff.mp J,zero_mul]
 rw [D.read,E]
 simp [Finset.sum_range_succ]
theorem even_spin_labels(D:CompactCharacter false):
 D.multiplicity 0=5∧D.multiplicity 1=0∧D.multiplicity 2=1∧
 ∀n>2,D.multiplicity n=0:=by
 obtain ⟨A,B,C,_,_⟩:=even_weight_table
 have X:=finite_read false D 2
 have Y:=finite_read false D 1
 have Z:=finite_read false D 0
 rw [A] at X;rw [B] at Y;rw [C] at Z
 norm_num [irreducibleWeight] at X Y Z
 exact ⟨by omega,by omega,by omega,no_higher false D⟩
theorem odd_spin_labels(D:CompactCharacter true):
 D.multiplicity 0=0∧D.multiplicity 1=4∧D.multiplicity 2=0∧
 ∀n>2,D.multiplicity n=0:=by
 obtain ⟨A,B,C,_,_⟩:=odd_weight_table
 have X:=finite_read true D 2
 have Y:=finite_read true D 1
 have Z:=finite_read true D 0
 rw [A] at X;rw [B] at Y;rw [C] at Z
 norm_num [irreducibleWeight] at X Y Z
 exact ⟨by omega,by omega,by omega,no_higher true D⟩
#print axioms weight_range
#print axioms even_weight_table
#print axioms odd_weight_table
#print axioms even_spin_labels
#print axioms odd_spin_labels
end AdS5CFT4.SUSY.MassiveRest
