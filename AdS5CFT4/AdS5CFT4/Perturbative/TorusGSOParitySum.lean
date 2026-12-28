import AdS5CFT4.Perturbative.TorusGSOTheta

/-! Actual odd/even sublattice summation. The unit-Jacobian
Hadamard lattice correspondence gives the abstruse identity for
every complex τ above the real line. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex Set

def evenSet : Set Z4 := {z|sum4 z%2=0}
def oddSet : Set Z4 := {z|sum4 z%2=1}

theorem parity_complement : evenSetᶜ=oddSet:=by
  ext z
  change (¬sum4 z%2=0) ↔ sum4 z%2=1
  omega

theorem weight_difference (τ:ℂ)(z:Z4):
    weightInteger τ z - weightSigned τ z =
      oddSet.indicator (fun z=>2*weightInteger τ z) z:=by
  by_cases h:sum4 z%2=0
  · have H:z∉oddSet:=by
      change sum4 z%2≠1
      omega
    simp [weightSigned,chargeSign,h,H]
  · have H:z∈oddSet:=by
      change sum4 z%2=1
      omega
    simp [weightSigned,chargeSign,h,H]
    ring

theorem integer_parity_split {τ:ℂ}(h:0<τ.im):
    theta3 τ^4-theta4 τ^4=2*(∑' z:OddLattice, weightInteger τ z.val):=by
  rw [theta3_quartic h,theta4_quartic h,←(weightInteger_abs h).of_norm.tsum_sub (weightSigned_abs h).of_norm]
  simp_rw [weight_difference]
  rw [←tsum_subtype oddSet]
  exact tsum_mul_left

theorem half_parity_equal (τ:ℂ):
    (∑' z:EvenLattice,weightHalf τ z.val)=(∑' z:OddLattice,weightHalf τ z.val):=by
  have H:=halfParityEquiv.tsum_eq (fun z:OddLattice=>weightHalf τ z.val)
  rw [←H]
  apply tsum_congr
  intro z
  change weightHalf τ z.val=weightHalf τ (flip z.val)
  unfold weightHalf
  rw [flip_energy]

theorem half_integer_equal (τ:ℂ):
    (∑' z:OddLattice,weightInteger τ z.val)=(∑' z:EvenLattice,weightHalf τ z.val):=by
  have H:=oddHalfEquiv.tsum_eq (fun z:EvenLattice=>weightHalf τ z.val)
  rw [←H]
  apply tsum_congr
  intro z
  change weightInteger τ z.val=weightHalf τ (halfOfOdd z.val)
  unfold weightInteger weightHalf
  rw [half_energy]
  push_cast
  congr 1
  ring

theorem half_parity_split {τ:ℂ}(h:0<τ.im):
    theta2 τ^4=2*(∑' z:EvenLattice,weightHalf τ z.val):=by
  rw [theta2_quartic h]
  have H:Summable (weightHalf τ):=(weightHalf_abs h).of_norm
  rw [←H.tsum_subtype_add_tsum_subtype_compl evenSet]
  rw [parity_complement]
  change (∑' z:EvenLattice,weightHalf τ z.val)+(∑' z:OddLattice,weightHalf τ z.val)=_
  rw [←half_parity_equal]
  ring

/-- Identity established from the actual absolutely summable
quartic series and parity lattice equivalences. -/
theorem jacobi_abstruse {τ:ℂ}(h:0<τ.im):
    theta3 τ^4-theta4 τ^4-theta2 τ^4=0:=by
  rw [integer_parity_split h,half_parity_split h,half_integer_equal,sub_self]

#print axioms jacobi_abstruse
#print axioms integer_parity_split
#print axioms half_parity_split
end AdS5CFT4.Perturbative.GSO
