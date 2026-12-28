import AdS5CFT4.Moduli.CoulombHessian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Set-level gauge quotient, with actual determinant-one gauge
transformations for SU(N) at every positive rank. This is classical,
not an assertion about a quantum measure or interacting correlators. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix

theorem GaugeEquivalent.refl {N : ℕ} (X : Scalars N) : GaugeEquivalent X X :=
  ⟨1, fun I ↦ by simp⟩

theorem GaugeEquivalent.symm {N : ℕ} {X Y : Scalars N} (h : GaugeEquivalent X Y) :
    GaugeEquivalent Y X := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U⁻¹,fun I ↦ ?_⟩
  change Y I * star U.val = star U.val * X I
  calc
    Y I * star U.val = (star U.val * U.val) * Y I * star U.val := by
      rw [Matrix.UnitaryGroup.star_mul_self, one_mul]
    _ = star U.val * (U.val * Y I) * star U.val := by rw [Matrix.mul_assoc (star U.val) U.val]
    _ = star U.val * (X I * U.val) * star U.val := by rw [hU]
    _ = star U.val * X I := by
      simp only [Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.property, mul_one]

theorem GaugeEquivalent.trans {N : ℕ} {X Y Z : Scalars N} (h : GaugeEquivalent X Y)
    (k : GaugeEquivalent Y Z) : GaugeEquivalent X Z := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  exact ⟨U*V, fun I ↦ by
    change X I * (U.val*V.val) = U.val*V.val*Z I
    rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, hV, ← Matrix.mul_assoc]⟩

theorem GaugeEquivalent.trace_eq {N : ℕ} {X Y : Scalars N} (h : GaugeEquivalent X Y)
    (I : Fin 6) : (X I).trace = (Y I).trace := by
  obtain ⟨U,hU⟩ := h
  calc
    (X I).trace = (X I * U.val * star U.val).trace := by
      rw [Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.property, mul_one]
    _ = (star U.val * (U.val * Y I)).trace := by rw [hU, Matrix.trace_mul_comm]
    _ = (Y I).trace := by rw [← Matrix.mul_assoc, Matrix.UnitaryGroup.star_mul_self, one_mul]

/-- Compact adjoint gauge-equivalence does not depend on allowing the
central U(1): the conjugating matrix can be made determinant one. -/
theorem special_gauge_iff {N : ℕ} (hN : 0 < N) (X Y : Scalars N) :
    (∃ U : Matrix.unitaryGroup (Fin N) ℂ, U.val.det = 1 ∧
      ∀ I, X I * U.val = U.val * Y I) ↔ GaugeEquivalent X Y := by
  classical
  constructor
  · rintro ⟨U,_,h⟩
    exact ⟨U,h⟩
  · rintro ⟨U,hU⟩
    have hu : U.val.det ∈ unitary ℂ := Matrix.det_of_mem_unitary U.prop
    have hd : ‖U.val.det‖ = 1 := CStarRing.norm_of_mem_unitary hu
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det⁻¹ hN
    have hc1 : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp <| by
      simp [← norm_pow, hc, hd]
    have hcstar : star c * c = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hc1]
      norm_num
    let W : Matrix.unitaryGroup (Fin N) ℂ := ⟨c • U.val, by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [star_smul, smul_mul_assoc, mul_smul_comm, Matrix.UnitaryGroup.star_mul_self,
        smul_smul, hcstar, one_smul]⟩
    refine ⟨W,?_,fun I ↦ ?_⟩
    · change (c • U.val).det = 1
      rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ (Matrix.UnitaryGroup.det_isUnit U).ne_zero]
    · change X I * (c • U.val) = (c • U.val) * Y I
      rw [mul_smul_comm, hU, smul_mul_assoc]

def vacuum (N : ℕ) (g : ℝ) := {X : Scalars N // HermitianScalars X ∧ scalarPotential g X = 0}
def centered {N : ℕ} (x : Positions N) : Prop := ∀ I, ∑ a, x a I = 0

def vacuumOrbit (N : ℕ) (g : ℝ) : Setoid (vacuum N g) where
  r X Y := GaugeEquivalent X.val Y.val
  iseqv := ⟨fun X ↦ GaugeEquivalent.refl X.val, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

def WeylOrbit (N : ℕ) : Setoid (Positions N) where
  r x y := ∃ π : Equiv.Perm (Fin N), ∀ a, x (π a) = y a
  iseqv := ⟨fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩, by
    rintro a b ⟨π,h⟩
    exact ⟨π.symm, fun i ↦ by simpa using (h (π.symm i)).symm⟩, by
    rintro a b c ⟨π,h⟩ ⟨σ,k⟩
    exact ⟨σ.trans π, fun i ↦ (h (σ i)).trans (k i)⟩⟩

def diagonalVacuum {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N) : vacuum N g :=
  ⟨diagonalScalars x, diagonalScalars_hermitian x,
    (scalarPotential_zero_iff hg (diagonalScalars_hermitian x)).mpr fun _ _ ↦
      Matrix.commute_diagonal _ _⟩

def ofWeyl {N : ℕ} {g : ℝ} (hg : g ≠ 0) :
    Quotient (WeylOrbit N) → Quotient (vacuumOrbit N g) :=
  Quotient.map (diagonalVacuum hg) fun x y h ↦ (ordered_positions_gauge_iff x y).mpr h

/-- An actual bijection from unordered N-tuples in R⁶ to U(N)-orbits
of the zero locus of the original potential. -/
def classicalCoulombBranch {N : ℕ} {g : ℝ} (hg : g ≠ 0) :
    Quotient (WeylOrbit N) ≃ Quotient (vacuumOrbit N g) :=
  Equiv.ofBijective (ofWeyl hg) ⟨by
    intro ξ η
    induction ξ using Quotient.inductionOn with | _ x =>
      induction η using Quotient.inductionOn with | _ y =>
        intro hh
        exact Quotient.sound ((ordered_positions_gauge_iff x y).mp (Quotient.exact hh)), by
    intro ξ
    induction ξ using Quotient.inductionOn with | _ X =>
      obtain ⟨x,h⟩ := scalarVacuum_diagonalizable X.prop.1 hg X.prop.2
      exact ⟨Quotient.mk _ x, Quotient.sound h.symm⟩⟩

/-- Every trace-free finite-rank vacuum has a determinant-one diagonalizer
with vanishing vector center of mass. Conversely every centered diagonal
configuration has zero potential and zero trace. -/
theorem specialCoulombRepresentatives {N : ℕ} (hN : 0 < N) {g : ℝ} (hg : g ≠ 0)
    (X : vacuum N g) :
    (∀ I, (X.val I).trace = 0) ↔ ∃ x : Positions N, centered x ∧
      ∃ U : Matrix.unitaryGroup (Fin N) ℂ, U.val.det = 1 ∧
        ∀ I, X.val I * U.val = U.val * diagonalScalars x I := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := scalarVacuum_diagonalizable X.prop.1 hg X.prop.2
    refine ⟨x,(diagonal_traceless_iff x).mp fun I ↦ (hx.trace_eq I).symm.trans (h I),?_⟩
    exact (special_gauge_iff hN _ _).mpr hx
  · rintro ⟨x,hx,hU⟩ I
    exact (((special_gauge_iff hN _ _).mp hU).trace_eq I).trans ((diagonal_traceless_iff x).mpr hx I)

/-- Uniqueness modulo S_N for SU(N), at regular and singular vacua. -/
theorem special_diagonal_gauge_iff {N : ℕ} (hN : 0 < N) (x y : Positions N) :
    (∃ U : Matrix.unitaryGroup (Fin N) ℂ, U.val.det = 1 ∧
      ∀ I, diagonalScalars x I * U.val = U.val * diagonalScalars y I) ↔
      ∃ π : Equiv.Perm (Fin N), ∀ a, x (π a) = y a :=
  (special_gauge_iff hN _ _).trans (ordered_positions_gauge_iff x y)

#print axioms classicalCoulombBranch
#print axioms specialCoulombRepresentatives
#print axioms special_diagonal_gauge_iff
end AdS5CFT4.Moduli
