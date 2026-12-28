import AdS5CFT4.SUSY.CompactMixedPhysicalCut
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Actual polynomial bound on the complete finite-color
length-sector dimension, derived from true support restriction
and exterior basis, not combinatorial trace overcounting. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma fermionFock_dim(N:ℕ):Module.finrank ℂ (F N)=2^(N^2):=by
  rw [Module.finrank_eq_card_basis (DerivativeFermion.ebasis 1 N)]
  simp [DerivativeFermion.Ix,DerivativeFermion.Mode,pow_two]

lemma occBound_card(N l:ℕ)[Fintype (occBound N l)]:
    Fintype.card (occBound N l)≤(l+1)^(N^2):=by
  let f:(occBound N l)→(Color N→Fin (l+1)):=fun t p=>⟨t.1 p,Nat.lt_succ_of_le (t.2 p)⟩
  have h:Function.Injective f:=by
    intro t s E
    apply Subtype.ext;ext p
    exact congrArg Fin.val (congrFun E p)
  have E:=Fintype.card_le_of_injective f h
  simpa [Color,pow_two] using E

theorem actual_physical_dim_bound(N l:ℕ):
    Module.finrank ℂ (physicalCut N l)≤(2:ℕ)^(N^2)*(l+1)^(N^2):=by
  letI : Module.Finite ℂ (F N):=Module.Finite.of_basis (DerivativeFermion.ebasis 1 N)
  letI : Finite (occBound N l):=occBound_finite N l
  letI : Fintype (occBound N l):=Fintype.ofFinite _
  let E : (Finsupp.supported (F N) ℂ (occBound N l)) ≃ₗ[ℂ]
      ((occBound N l)→₀F N):=Finsupp.supportedEquivFinsupp (occBound N l)
  letI : FiniteDimensional ℂ (Finsupp.supported (F N) ℂ (occBound N l)):=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  have h:physicalCut N l ≤ Finsupp.supported (F N) ℂ (occBound N l):=
    (show physicalCut N l≤lengthCut N l from inf_le_left).trans (actual_length_support_bound N l)
  calc
    _≤Module.finrank ℂ (Finsupp.supported (F N) ℂ (occBound N l)):=Submodule.finrank_mono h
    _=Module.finrank ℂ ((occBound N l)→₀F N):=LinearEquiv.finrank_eq E
    _=Fintype.card (occBound N l)*Module.finrank ℂ (F N):=Module.finrank_finsupp ℂ (F N)
    _≤(2:ℕ)^(N^2)*(l+1)^(N^2):=by
      rw [fermionFock_dim,mul_comm]
      exact Nat.mul_le_mul_left _ (occBound_card N l)

#print axioms fermionFock_dim
#print axioms actual_physical_dim_bound
end AdS5CFT4.SUSY.CompactMixed
