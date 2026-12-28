import AdS5CFT4.Moduli.CoulombHessian
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The mass operator for an ordered pair of colors is obtained by the
Gram form of the linearized commutators in the original potential. The
six-vector displacement is real, the root perturbation is complex; its
oppositely oriented partner is fixed by Hermitian conjugation. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped BigOperators

abbrev RealSix := Fin 6 → ℝ
abbrev ComplexSix := Fin 6 → ℂ

def massSq (d : RealSix) : ℝ := ∑ I, d I ^ 2
def rootNormSq (y : ComplexSix) : ℝ := ∑ I, Complex.normSq (y I)
def longitudinal (d : RealSix) (y : ComplexSix) : ℂ := ∑ I, (d I : ℂ) * y I
def wedgeSq (d : RealSix) (y : ComplexSix) : ℝ :=
  ∑ I, ∑ J, Complex.normSq ((d I : ℂ)*y J - (d J : ℂ)*y I)

private theorem real_complex_minor (a b : ℝ) (u v : ℂ) :
    Complex.normSq ((a:ℂ)*v - (b:ℂ)*u) =
      a^2 * Complex.normSq v + Complex.normSq u * b^2 -
      2*((a*u.re)*(b*v.re)+(a*u.im)*(b*v.im)) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- Real-complex Gram determinant; no finite-spin sample or fitted mass. -/
theorem wedge_gram (d : RealSix) (y : ComplexSix) :
    wedgeSq d y = 2*(massSq d * rootNormSq y - Complex.normSq (longitudinal d y)) := by
  have normLong : Complex.normSq (longitudinal d y) =
      (∑ i, d i*(y i).re)*(∑ i, d i*(y i).re) +
      (∑ i, d i*(y i).im)*(∑ i, d i*(y i).im) := by
    simp [Complex.normSq_apply, longitudinal, Complex.mul_re, Complex.mul_im]
  rw [normLong]
  unfold wedgeSq massSq rootNormSq
  simp only [real_complex_minor, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The root decomposition of the coefficient verified as the real t→0
limit of V(x+tY)/t². Ordered (a,b) and (b,a) are both included, exactly
as in the color trace. -/
theorem quadraticCoefficient_roots {N : ℕ} (g : ℝ) (x : Positions N) (Y : Scalars N) :
    quadraticCoefficient g x Y = (4*g^2)⁻¹ *
      ∑ a, ∑ b, wedgeSq (displacement x a b) (fun I ↦ Y I a b) := by
  unfold quadraticCoefficient frobeniusSq wedgeSq
  simp only [linearBracket_entry]
  congr 1
  conv_lhs => enter [2,I,2,J]; rw [Finset.sum_comm]
  conv_lhs => enter [2,I]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => enter [2,I]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The matrix is |d|² 1 - d⊗d, with canonical kinetic metric. -/
def rootMass (d : RealSix) (y : ComplexSix) : ComplexSix := fun I ↦
  (massSq d : ℂ) * y I - (d I : ℂ) * longitudinal d y

theorem actual_mass_action (d : RealSix) (y : ComplexSix) (I : Fin 6) :
    ∑ J, (d J : ℂ)*((d J : ℂ)*y I - (d I : ℂ)*y J) = rootMass d y I := by
  simp only [rootMass, massSq, longitudinal, Complex.ofReal_sum, Complex.ofReal_pow,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem root_mass_longitudinal (d : RealSix) (c : ℂ) :
    rootMass d (fun I ↦ c*(d I : ℂ)) = 0 := by
  have h : longitudinal d (fun I ↦ c*(d I : ℂ)) = c*(massSq d : ℂ) := by
    simp only [longitudinal, massSq, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext I
  simp only [rootMass, h, Pi.zero_apply]
  ring

theorem root_mass_transverse (d : RealSix) {y : ComplexSix} (hy : longitudinal d y = 0) :
    rootMass d y = fun I ↦ (massSq d : ℂ)*y I := by
  funext I
  simp [rootMass, hy]

theorem root_mass_collision (y : ComplexSix) : rootMass 0 y = 0 := by
  funext I
  simp [rootMass, massSq]

theorem massSq_ne_of_nonzero {d : RealSix} (hd : d ≠ 0) : massSq d ≠ 0 := by
  intro h
  apply hd
  funext i
  have zz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (d j))).mp h i (Finset.mem_univ _)
  change d i = 0
  simpa using zz

theorem root_mass_kernel {d : RealSix} (hd : d ≠ 0) (y : ComplexSix) :
    rootMass d y = 0 ↔ ∃ c : ℂ, ∀ I, y I = c*(d I : ℂ) := by
  constructor
  · intro h
    have hm : (massSq d : ℂ) ≠ 0 := by exact_mod_cast massSq_ne_of_nonzero hd
    refine ⟨longitudinal d y / (massSq d : ℂ), fun I ↦ ?_⟩
    have hh := congrFun h I
    simp only [rootMass, Pi.zero_apply, sub_eq_zero] at hh
    field_simp
    linear_combination hh
  · rintro ⟨c,h⟩
    simpa only [funext h] using root_mass_longitudinal d c

def longitudinalMap (d : RealSix) : ComplexSix →ₗ[ℂ] ℂ where
  toFun := longitudinal d
  map_add' y z := by simp [longitudinal, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [longitudinal, Finset.mul_sum, mul_left_comm]

theorem longitudinalMap_surjective {d : RealSix} (hd : d ≠ 0) :
    Function.Surjective (longitudinalMap d) := by
  have hm : (massSq d : ℂ) ≠ 0 := by exact_mod_cast massSq_ne_of_nonzero hd
  intro z
  let c := z / (massSq d : ℂ)
  refine ⟨fun i ↦ c * (d i : ℂ), ?_⟩
  change (∑ i, (d i : ℂ) * (c*(d i : ℂ))) = z
  calc
    _ = c * (massSq d : ℂ) := by
      simp only [massSq, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = z := div_mul_cancel₀ z hm

theorem transverse_five {d : RealSix} (hd : d ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (longitudinalMap d)) = 5 := by
  have e := (longitudinalMap d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (longitudinalMap_surjective hd)] at e
  simp at e
  omega

#print axioms quadraticCoefficient_roots
#print axioms wedge_gram
#print axioms root_mass_kernel
#print axioms transverse_five
end AdS5CFT4.Moduli
