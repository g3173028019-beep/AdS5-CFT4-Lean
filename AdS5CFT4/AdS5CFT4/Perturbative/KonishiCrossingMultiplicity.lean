import AdS5CFT4.Perturbative.KonishiCrossingEvolution
import AdS5CFT4.Protected.KKPolarizations

/-! Bind the actual angular SO(6) symmetric-traceless rank to the
unit real disconnected singlet Gram. Per-component cubic input
is the normalized opposite-charge coefficient of 1410.4746 (3.2).
The two-cross-contraction Gram convention is explicitly visible.
This is a selected leading disconnected sector; additional
dynamical states or higher nonplanar effects are not excluded. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Complex Filter
open scoped Topology ComplexConjugate

def polarizations (k : ℕ) := Module.finrank ℂ (Protected.KK.Polarization.tracelessTensors k)

theorem actual_multiplicity (k : ℕ) :
    (polarizations k:ℝ)=((k:ℝ)+3)*(k+4:ℝ)^2*(k+5:ℝ)/12 := by
  have A:=Protected.KK.Polarization.SO6_multiplicity k
  have B:=congrArg (fun q:ℚ=>(q:ℝ)) A
  push_cast at B
  unfold polarizations
  linarith

theorem multiplicity_pos (k : ℕ) : 0<polarizations k := by
  have H:0<(polarizations k:ℝ):=by rw [actual_multiplicity];positivity
  exact_mod_cast H

/-- A complex charged normalized pair has the same invariant coupling
as an individual real orthonormal component, not sqrt(2) times it.
For the opposite-charge pair its bilinear contraction is one. -/
def chargedSource {M:ℕ} (u v:Fin M→ℂ) (c:ℝ) :=
  ∑ i:Fin M,u i*v i*(c:ℂ)

theorem chargedSource_unit {M:ℕ} (u:Fin M→ℂ) (c:ℝ)
    (U:∑ i, (‖u i‖^2:ℝ)=1) :
    chargedSource u (fun i=>conj (u i)) c=(c:ℂ) := by
  unfold chargedSource
  simp_rw [Complex.mul_conj',mul_comm _ (c:ℂ),←Finset.mul_sum]
  push_cast [←Complex.ofReal_pow]
  rw [←Complex.ofReal_sum,U,Complex.ofReal_one,mul_one]

/-- Actual charged-pair projection onto the unit Euclidean singlet,
with the external components independently Hermitian normalized. -/
theorem charged_external_unit {M:ℕ} (u:Fin M→ℂ) (U:∑ i,(‖u i‖^2:ℝ)=1) :
    (∑ i:Fin M,∑ j:Fin M,u i*conj (u j)*
      ((singlet M i j+singlet M j i:ℝ):ℂ))=(extUnit M:ℂ) := by
  classical
  unfold singlet extUnit kr
  have S (i j:Fin M):((if i=j then (1:ℝ) else 0)/sqrt (2*(M:ℝ))+
    (if j=i then (1:ℝ) else 0)/sqrt (2*(M:ℝ)):ℝ)=
      (if i=j then 2/sqrt (2*(M:ℝ)) else 0):=by
    by_cases H:i=j <;>simp [H,eq_comm] <;>ring
  have T (i j:Fin M):((if i=j then 2/sqrt (2*(M:ℝ)) else 0:ℝ):ℂ)=
      if i=j then ((2/sqrt (2*(M:ℝ)):ℝ):ℂ) else 0 := by split <;>simp
  simp_rw [S,T,mul_ite,mul_zero]
  simp [Finset.sum_ite_eq',Complex.mul_conj']
  rw [←Finset.sum_mul]
  have H : (∑ i:Fin M,(‖u i‖:ℂ)^2)=1:=by exact_mod_cast U
  rw [H,one_mul]

/-- Under the literal two-cross-contraction radial norm, the
source OPE residue divided by the normalized doubletrace OPE
coefficient equals the actual signed log mixing magnitude.
This records the normalization, not an assertion about conventions
left implicit in either primary source. -/
theorem selected_resonance (k : ℕ) {N:ℝ} (hn:0<N) :
    let J:ℝ:=k+2
    let M:=polarizations k
    (2*J+radius 0 (-mixingUnit J N M))-(2*J-radius 0 (-mixingUnit J N M))=
      2*ASource J N/extUnit M := by
  dsimp only
  obtain ⟨_,_,E⟩:=unit_weight_resonance (show 1<(k:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) k]) hn (polarizations k) (multiplicity_pos k)
  rw [E,mixingUnit_exact _ _ _ (multiplicity_pos k)]
  ring

#print axioms actual_multiplicity
#print axioms chargedSource_unit
#print axioms charged_external_unit
#print axioms selected_resonance
end AdS5CFT4.Perturbative.KonishiCrossing
