import AdS5CFT4.SUSY.StressChiral
import AdS5CFT4.Protected.StressTensorOPE

/-! # Normalize the protected channel by the actual six-leg color contraction
The independent Wick sum over all 15 matchings (8 survivors) and its
independently computed two-point normalizations give exactly the chiral
stress coefficient prescribed by 2/c. This is a finite-N free-theory
normalization check, not an interacting nonrenormalization theorem. -/
noncomputable section
namespace AdS5CFT4.SUSY.StressChiral
open AdS5CFT4.Gauge.Anomaly AdS5CFT4.Protected.StressWick
def stressWeight (N:ℕ) : ℂ := ((measuredOPE (adjointDim N))^2:ℝ)
def chiral (N:ℕ) (z:ℂ) : Fin 3→ℂ := ![stressWeight N/2*ha2 z,-stressWeight N*ha1 z,0]

theorem wick_stress {N:ℕ} (N2:2≤N) : stressWeight N=2/(freeC (adjointDim N):ℂ) := by
  have rank:=actual_adjoint_rank N (by omega)
  have n2 : 4≤N^2 := by nlinarith [Nat.mul_le_mul N2 N2]
  have pos : 0<adjointDim N := by omega
  rw [stressWeight,measuredOPE_sq pos,(free_count _).2]
  push_cast; ring

/-- No division by z: the three formulas hold on the entire open disk. -/
theorem stress_channels {N:ℕ} (N2:2≤N) {z:ℂ} (hz:‖z‖<1) :
    let w:ℂ:=8/((N:ℂ)^2-1)
    z*chiral N z 0= -3*w/2*((2-z)*L z-2*z) ∧
      chiral N z 1= -w*L z ∧ chiral N z 2=0 := by
  dsimp only
  have hf : stressWeight N=8/((N:ℂ)^2-1) := (wick_stress N2).trans (su_stress_factor N N2)
  change z*(stressWeight N/2*ha2 z)=_ ∧ -stressWeight N*ha1 z=_ ∧ 0=0
  rw [hf,chiral1 hz]
  exact ⟨by linear_combination (8/((N:ℂ)^2-1)/2)*chiral2 hz,rfl,rfl⟩

#print axioms wick_stress
#print axioms stress_channels
end AdS5CFT4.SUSY.StressChiral
