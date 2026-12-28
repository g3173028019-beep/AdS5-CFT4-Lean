import AdS5CFT4.Perturbative.QuarterBPSCycles
import AdS5CFT4.Protected.PlanarTraceLimit
import AdS5CFT4.Perturbative.BargmannTransport

/-! # Exact Gram of the seven physically wired quartic trace observables
All four independent species-preserving sewings are included. Each of their
actual permutation cycles is counted, including singleton loops. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open Finset Matrix
open AdS5CFT4.Protected ColorLoops
open TwoFlavorWick
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly)
open MvPolynomial
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false

def countCode : Fin 7 → Fin 7 → Fin 5 → ℕ :=
  ![![![0,0,0,0,4], ![0,0,4,0,0], ![0,0,0,4,0], ![0,4,0,0,0], ![0,0,0,4,0], ![0,0,0,4,0], ![0,4,0,0,0]],
    ![![0,0,4,0,0], ![0,0,2,0,2], ![0,2,0,2,0], ![0,0,0,4,0], ![0,4,0,0,0], ![0,4,0,0,0], ![0,2,0,2,0]],
    ![![0,0,0,4,0], ![0,2,0,2,0], ![0,0,3,0,1], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0]],
    ![![0,4,0,0,0], ![0,0,0,4,0], ![0,0,4,0,0], ![0,0,2,0,2], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0]],
    ![![0,0,0,4,0], ![0,4,0,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,0,0,4], ![0,0,4,0,0], ![0,0,4,0,0]],
    ![![0,0,0,4,0], ![0,4,0,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,0,0,4], ![0,0,4,0,0]],
    ![![0,4,0,0,0], ![0,2,0,2,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,4,0,0], ![0,0,3,0,1]]]

theorem census_exact (a b : Fin 7) (c : Fin 5) : census a b c=countCode a b c := by
  exact (show ∀ a b c, census a b c=countCode a b c by decide) a b c

def basis (N : ℕ) (a : Fin 7) : MatrixPoly (N+N) :=
  operator f2 (wiring a)

def gram (N : ℕ) (a b : Fin 7) : ℂ :=
  ∑ c : Fin 5, (countCode a b c : ℂ)*(N:ℂ)^c.val

theorem basis_gram (N : ℕ) (a b : Fin 7) :
    Gaussian.inner (basis N a) (basis N b)=gram N a b := by
  classical
  rw [basis,basis,measured_two_flavor]
  simp_rw [sewings_exact,←count_eq]
  rw [←Finset.sum_filter]
  -- Group the actual surviving sewings by the exact color-loop exponent.
  let q (p : TraceType 4) : Fin 5 :=
    ⟨orbitCount (loopPerm (wiring a) (wiring b) p), by
      rw [count_eq];have := Planar.cycles_le (loopPerm (wiring a) (wiring b) p);omega⟩
  have he (p : TraceType 4) : (q p).val=orbitCount (loopPerm (wiring a) (wiring b) p) := rfl
  rw [show univ.filter (fun p : TraceType 4=>p∈sewings)=sewings by simp]
  change (∑ p ∈ sewings, (N:ℂ)^(q p).val)=_
  rw [←Finset.sum_fiberwise_of_maps_to (t:=(univ : Finset (Fin 5))) (g:=q)
    (fun _ _=>mem_univ _) (fun p=> (N:ℂ)^(q p).val)]
  unfold gram
  apply Finset.sum_congr rfl
  intro c _
  calc
    (∑ p ∈ sewings.filter (fun p=>q p=c), (N:ℂ)^(q p).val) =
        ∑ _p ∈ sewings.filter (fun p=>q p=c), (N:ℂ)^c.val := by
      exact Finset.sum_congr rfl (fun p hp=>by rw [(mem_filter.mp hp).2])
    _ = (countCode a b c : ℂ)*(N:ℂ)^c.val := by
      rw [Finset.sum_const,nsmul_eq_mul,←census_exact]
      congr 2

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.census_exact
#print axioms AdS5CFT4.Perturbative.Quarter.basis_gram
