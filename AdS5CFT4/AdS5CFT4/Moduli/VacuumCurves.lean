import AdS5CFT4.Moduli.KernelSlice
import AdS5CFT4.Moduli.Transport
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Actual unitary curves and integrable scalar zero modes. The generators
from the Hermitian kernel slice are exponentiated with real parameter t.
A block-diagonal displacement can be followed without lifting the energy
precisely when its residual classical commutators vanish. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

def expGauge {N : ℕ} {K : Color N} (hK : K.IsHermitian) (t : ℝ) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  selfAdjoint.expUnitary (t • (⟨K,hK⟩ : selfAdjoint (Color N)))

theorem expGauge_val {N : ℕ} {K : Color N} (hK : K.IsHermitian) (t : ℝ) :
    (expGauge hK t).val = exp (t • (Complex.I • K)) := by
  change exp (Complex.I • (t • K)) = _
  rw [smul_comm Complex.I t]

theorem expGauge_zero {N : ℕ} {K : Color N} (hK : K.IsHermitian) :
    (expGauge hK 0).val = 1 := by simp [expGauge_val]

theorem expGauge_velocity {N : ℕ} {K : Color N} (hK : K.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ (expGauge hK t).val) (Complex.I • K) 0 := by
  simpa only [expGauge_val, zero_smul, exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const (Complex.I • K) (0 : ℝ))

/-- Apply the actual unitary exp(itK) to the affine residual field. -/
def bentFields {N : ℕ} (x : Positions N) {K : Color N} (hK : K.IsHermitian)
    (R : Scalars N) (t : ℝ) : Scalars N :=
  conjugateFields (expGauge hK t) (shiftedScalars x R t)

theorem bentFields_zero {N : ℕ} (x : Positions N) {K : Color N} (hK : K.IsHermitian)
    (R : Scalars N) : bentFields x hK R 0 = diagonalScalars x := by
  funext I
  change (expGauge hK 0).val * _ * star (expGauge hK 0).val = _
  simp [expGauge_zero, shiftedScalars]

theorem bentFields_velocity {N : ℕ} (x : Positions N) {K : Color N} (hK : K.IsHermitian)
    (R : Scalars N) (I : Fin 6) :
    HasDerivAt (fun t : ℝ ↦ bentFields x hK R t I) (gaugeVariation x K I + R I) 0 := by
  let D := diagonalScalars x I
  have hv : HasDerivAt (fun t : ℝ ↦ t • R I) (R I) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (R I)
  have ha := (hasDerivAt_const (0 : ℝ) D).add hv
  have hu := expGauge_velocity hK
  have hp := (hu.mul ha).mul hu.star
  have hh : star (Complex.I • K) = -(Complex.I • K) := by
    rw [star_smul, show star K = K from hK.eq]
    simp
  convert hp using 1
  · funext t
    change (expGauge hK t).val * (D + (t:ℂ) • R I) * star (expGauge hK t).val =
      (expGauge hK t).val * (D + t • R I) * star (expGauge hK t).val
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  · simp only [Pi.add_apply, Pi.mul_apply, expGauge_zero, zero_smul, add_zero, zero_add, star_one, hh, one_mul, mul_one,
      mul_neg, smul_mul_assoc, mul_smul_comm, gaugeVariation, bracket, smul_sub, D]
    abel

theorem bentFields_exact_energy {N : ℕ} (g : ℝ) (x : Positions N) {K : Color N}
    (hK : K.IsHermitian) {R : Scalars N} (hR : HermitianScalars R)
    (hblock : ∀ I J, Commute (diagonalScalars x J) (R I)) (t : ℝ) :
    scalarPotential g (bentFields x hK R t) = t^4 * scalarPotential g R := by
  rw [bentFields, scalarPotential_conjugate]
  exact collision_quartic_exact g x hR
    (fun I ↦ (diagonal_centralizer_iff x (R I)).mp (hblock I)) t

theorem bentFields_vacuum_iff {N : ℕ} {g : ℝ} (hg : g ≠ 0)
    (x : Positions N) {K : Color N} (hK : K.IsHermitian) {R : Scalars N}
    (hR : HermitianScalars R) (hblock : ∀ I J, Commute (diagonalScalars x J) (R I))
    {t : ℝ} (ht : t ≠ 0) :
    scalarPotential g (bentFields x hK R t) = 0 ↔ ∀ I J, Commute (R I) (R J) := by
  rw [bentFields_exact_energy g x hK hR hblock, mul_eq_zero,
    or_iff_right (pow_ne_zero 4 ht), scalarPotential_zero_iff hg hR]

/-- Every regular scalar Hessian zero mode integrates to a true zero-energy
curve (including its Hermitian off-diagonal gauge part). This is stronger
than identifying the kernel dimensions or counting infinitesimal modes. -/
theorem regular_zero_mode_integrates {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N)
    (regular : Function.Injective x) {Y : Scalars N} (hY : HermitianScalars Y)
    (h0 : quadraticCoefficient g x Y = 0) :
    ∃ F : ℝ → Scalars N, F 0 = diagonalScalars x ∧
      (∀ t, HermitianScalars (F t) ∧ scalarPotential g (F t) = 0) ∧
      ∀ I, HasDerivAt (fun t ↦ F t I) (Y I) 0 := by
  obtain ⟨K,v,hK,h⟩ := regular_kernel_slice hg x regular hY h0
  let R := diagonalScalars v
  have hR : HermitianScalars R := diagonalScalars_hermitian v
  have hB (I J : Fin 6) : Commute (diagonalScalars x J) (R I) := Matrix.commute_diagonal _ _
  have hZ : scalarPotential g R = 0 :=
    (scalarPotential_zero_iff hg hR).mpr fun _ _ ↦ Matrix.commute_diagonal _ _
  refine ⟨bentFields x hK R,bentFields_zero x hK R,fun t ↦ ⟨?_,?_⟩,fun I ↦ ?_⟩
  · exact hermitian_conjugateFields _ (shiftedScalars_hermitian x hR t)
  · rw [bentFields_exact_energy g x hK hR hB, hZ, mul_zero]
  · rw [h I]
    exact bentFields_velocity x hK R I

#print axioms bentFields_velocity
#print axioms regular_zero_mode_integrates
end AdS5CFT4.Moduli
