import AdS5CFT4.Localization.BlackStringProduct
/-! # Evaluate the original quartic W, not just a power-law ansatz -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BlackStringInvariant
open BlackStringCartan BlackStringWeyl BlackStringProduct BlackR4Contraction
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem two_invariants : first (diagonal weights)=348 ∧ second (diagonal weights)= -336 := by
  unfold first second;simp_rw [actualA,actualB];decide +kernel

theorem castW {ι : Type*} [Fintype ι] (C : Tensor ι ℤ) :
    twiceW (fun a b c d ↦((C a b c d : ℤ) : ℝ))=((twiceW C:ℤ):ℝ) := by
  unfold twiceW first second A B;push_cast;rfl

def W (L H r : ℝ) := twiceW (tenC L H r)/2

theorem actual {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) :
    W L H r=180*(H^4/(L^2*r^4))^4 := by
  rw [W,ten_reduction hL hH hr,liftW,scaleW,castW,twiceW,two_invariants.1,two_invariants.2]
  unfold X;push_cast;ring

#print axioms two_invariants
#print axioms actual
end AdS5CFT4.Localization.BlackStringInvariant
