import AdS5CFT4.SUSY.FermionDilatationNormalOrder
import AdS5CFT4.Perturbative.SU11HarmonicLink
/-! Match the actual normal-order adjoint current with the
original Beisert single-fermion source, keeping its matrix
variation transpose explicitly. In (2.16),(2.22) the odd
fields require the graded anticommutator before the colons.
The source normal ordering removes the CAR vacuum contraction.
The actual harmonic oscillator pair coefficient was independently
measured, with H12 ΨΨ=2 ΨΨ and source C=h(1)=1.
No new Feynman integral or higher-loop formula is claimed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
def rawSource {N:ℕ}(i j:Fin N):Op N:=
 ∑k:Fin N,(C (i,k)*A (j,k)+A (k,i)*C (k,j))
theorem original_anticommutator {N:ℕ}(i j:Fin N):
 rawSource i j=gauge i j+(if i=j then (N:ℂ) • (1:Op N) else 0):=by
 unfold rawSource gauge
 have E1(k:Fin N):C (i,k)*A (j,k)+A (k,i)*C (k,j)=
  (E (i,k) (j,k)-E (k,j) (k,i))+δ (k,i) (k,j) • (1:Op N):=by
  rw [car_move,E,E];abel
 simp_rw [E1,Finset.sum_add_distrib]
 by_cases h:i=j <;>simp [δ,Prod.mk.injEq,h,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
theorem source_normal_read {N:ℕ}(i j:Fin N):
 rawSource i j-(if i=j then (N:ℂ) • (1:Op N) else 0)=gauge i j:=by rw [original_anticommutator,add_sub_cancel_right]

/-- Genuine same-polarized pair coefficient from the prior
independent four-constituent oscillator transport. -/
theorem source_density_coefficient:
 Perturbative.HarmonicCut.action
 (Perturbative.HarmonicCut.word4 (.a 0) (.c 3) (.a 0) (.c 3) false false true true)=
 (2:ℂ) • (Perturbative.HarmonicCut.Ψ false*Perturbative.HarmonicCut.Ψ true):=
 Perturbative.HarmonicCut.action_psipsi
#print axioms original_anticommutator
#print axioms source_density_coefficient
end AdS5CFT4.SUSY.FermionD2
