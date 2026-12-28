import AdS5CFT4.Moduli.D3RRHodge
/-! Actual original IIB Eq.(3) scalar five-form at T=I with
F=0 and one spacelike external scalar derivative along index 1.
The electric term is L (*₅e¹)∧(XY·DY)=−e^{0,2,3,4}∧α;
in the physical internal orthonormal frame L DY, α has the
actual components (XY)·V_j. Its magnetic companion is computed
using the signed 10d Hodge pairing on every five-form, not
a substitution of selfduality into a pseudo-action. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.IIB.RR Finset
open scoped BigOperators

def scalarInternalIx(j:Fin 5):IX:=⟨5+j.val,by omega⟩
def scalarElectricSlot(j:Fin 5):Sub 5:=
    ⟨insert (scalarInternalIx j) {0,2,3,4},by fin_cases j <;> decide⟩
def scalarMagneticSlot(j:Fin 5):Sub 5:=comp5 (scalarElectricSlot j)
def scalarSign(j:Fin 5):ℤ:=(-1)^j.val

theorem scalar_slot_orientation(j:Fin 5):
    shuffle (scalarElectricSlot j).val (scalarMagneticSlot j).val=scalarSign j ∧
    shuffle (scalarMagneticSlot j).val (scalarElectricSlot j).val= -scalarSign j ∧
    raising (scalarElectricSlot j)= -1 ∧ raising (scalarMagneticSlot j)=1 ∧
    scalarSign j^2=1:=by fin_cases j <;> decide

def signedScalarPair(I:Sub 5)(s:ℝ):Form 5:=fun J=>
    -volumeGen I J+s*volumeGen (comp5 I) J

theorem signed_scalar_selfdual(I:Sub 5)(s:ℝ)
    (a:(shuffle I.val (comp5 I).val:ℝ)=s)
    (b:(shuffle (comp5 I).val I.val:ℝ)= -s)
    (c:raising I= -1)(d:raising (comp5 I)=1)(h:s^2=1):
    HodgePair (signedScalarPair I s) (signedScalarPair I s):=by
  intro α
  have W:wedgeTop α (signedScalarPair I s)= -wedgeTop α (volumeGen I)+s*wedgeTop α (volumeGen (comp5 I)):=by
    unfold wedgeTop signedScalarPair
    rw [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    ring
  have E:inducedInner α (signedScalarPair I s)= -inducedInner α (volumeGen I)+s*inducedInner α (volumeGen (comp5 I)):=by
    unfold inducedInner signedScalarPair
    rw [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    ring
  rw [W,E,wedge_vol,wedge_vol,inner_vol,inner_vol,involute,a,b,c,d]
  push_cast
  linear_combination α I*h

def scalarSlotPair(j:Fin 5):Form 5:=signedScalarPair (scalarElectricSlot j) (scalarSign j:ℝ)

theorem scalar_pair_selfdual(j:Fin 5):HodgePair (scalarSlotPair j) (scalarSlotPair j):=by
  obtain ⟨a,b,c,d,h⟩:=scalar_slot_orientation j
  exact signed_scalar_selfdual _ _ (by exact_mod_cast a) (by exact_mod_cast b) c d (by exact_mod_cast h)

def scalarMixedFive(α:Fin 5→ℝ):Form 5:=fun I=>∑j:Fin 5,α j*scalarSlotPair j I

theorem actual_scalar_mixed_selfdual(α:Fin 5→ℝ):HodgePair (scalarMixedFive α) (scalarMixedFive α):=by
  intro β
  have W:wedgeTop β (scalarMixedFive α)=∑j:Fin 5,α j*wedgeTop β (scalarSlotPair j):=by
    unfold wedgeTop scalarMixedFive
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro I _
    ring
  have E:inducedInner β (scalarMixedFive α)=∑j:Fin 5,α j*inducedInner β (scalarSlotPair j):=by
    unfold inducedInner scalarMixedFive
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro I _
    ring
  rw [W,E]
  apply Finset.sum_congr rfl
  intro j _
  rw [scalar_pair_selfdual j β]
#print axioms scalar_pair_selfdual
#print axioms actual_scalar_mixed_selfdual
end AdS5CFT4.Gauge.KKNonAbelian
