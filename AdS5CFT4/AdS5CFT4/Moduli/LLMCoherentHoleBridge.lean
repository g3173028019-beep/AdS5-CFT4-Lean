import AdS5CFT4.Moduli.LLMCoherentDeterminant
import AdS5CFT4.Moduli.LLMFermionHole

/-! Same absolute normalization on the original gauge field and on the
spectator-integrated wave function in the LLM droplet; neither side is
defined as the other. The denominator is the filled N-body vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Ginibre MeasureTheory Finset
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped ComplexConjugate BigOperators
def spectatorKernel(N:ℕ)(z w:ℂ):ℂ:=
  (∫x,conj (removed N z x)*removed N w x ∂ensemble (Fin N))/
    (∫x,conj (slater (fun i:Fin N↦i.val) x)*slater (fun i:Fin N↦i.val) x ∂ensemble (Fin N))

theorem two_measures(N:ℕ)(z w:ℂ):
    AdS5CFT4.Protected.Gaussian.inner (insertion N z) (insertion N w)=spectatorKernel N z w:=by
  rw [overlap,spectatorKernel,removed_kernel,slater_norm _ Fin.val_injective]
  have nz:groundNorm N≠0:=mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (prod_ne_zero_iff.mpr (fun i _↦by exact_mod_cast Nat.factorial_ne_zero _))
  change _=(_*_)/groundNorm N
  field_simp
#print axioms two_measures
end AdS5CFT4.Moduli.LLM.Hole
