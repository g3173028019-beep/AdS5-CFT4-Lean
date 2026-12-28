import AdS5CFT4.Moduli.RootSpectrum

/-! Classical collision strata. A coincident color block is massless at
quadratic order, but it retains the *original interacting quartic* on that
block. For separated roots the only zero directions in the six complex
polarizations are infinitesimal adjoint gauge directions. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped BigOperators Matrix

theorem wedgeSq_eq_zero {d : RealSix} {y : ComplexSix} :
    wedgeSq d y = 0 ↔ ∀ I J, (d I : ℂ)*y J = (d J : ℂ)*y I := by
  constructor
  · intro h I J
    have a := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_nonneg
        fun j (_ : j ∈ Finset.univ) ↦ Complex.normSq_nonneg
          ((d i : ℂ)*y j - (d j : ℂ)*y i))).mp h I (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) ↦ Complex.normSq_nonneg
        ((d I : ℂ)*y j - (d j : ℂ)*y I))).mp a J (Finset.mem_univ _)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp b)
  · intro h
    simp [wedgeSq, h]

theorem wedgeSq_nonneg (d : RealSix) (y : ComplexSix) : 0 ≤ wedgeSq d y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem wedgeSq_zero_separated {d : RealSix} (hd : d ≠ 0) (y : ComplexSix) :
    wedgeSq d y = 0 ↔ ∃ c : ℂ, ∀ I, y I = c*(d I:ℂ) := by
  rw [wedgeSq_eq_zero]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hd
    have hnk : (d k : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact hk
    refine ⟨y k/(d k:ℂ),fun I ↦ ?_⟩
    field_simp
    linear_combination h k I
  · rintro ⟨c,h⟩ I J
    rw [h I,h J]
    ring

theorem Hessian_kernel_iff {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N) (Y : Scalars N) :
    quadraticCoefficient g x Y = 0 ↔ ∀ a b, x a ≠ x b →
      ∃ c : ℂ, ∀ I, Y I a b = c*(displacement x a b I : ℂ) := by
  rw [quadraticCoefficient_roots, mul_eq_zero,
    or_iff_right (by positivity : (4*g^2)⁻¹ ≠ 0)]
  have h₂ : ∀ a b, 0 ≤ wedgeSq (displacement x a b) (fun I ↦ Y I a b) :=
    fun _ _ ↦ wedgeSq_nonneg _ _
  have hdis (a b : Fin N) : displacement x a b = 0 ↔ x a = x b := by
    constructor
    · intro h
      funext I
      exact sub_eq_zero.mp (congrFun h I)
    · intro h
      funext I
      simp [displacement,h]
  constructor
  · intro h a b hab
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      fun a (_ : a ∈ Finset.univ) ↦ Finset.sum_nonneg (fun b _ ↦ h₂ a b)).mp h a (Finset.mem_univ _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg
      fun b (_ : b ∈ Finset.univ) ↦ h₂ a b).mp ha b (Finset.mem_univ _)
    exact (wedgeSq_zero_separated (fun he ↦ hab ((hdis a b).mp he)) _).mp hb
  · intro h
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases he : x a = x b
    · rw [(hdis a b).mpr he]
      simp [wedgeSq]
    · exact (wedgeSq_zero_separated (fun e ↦ he ((hdis a b).mp e)) _).mpr (h a b he)

/-- Adjoint gauge variation in the Hermitian convention: X ↦ exp(i t K)
X exp(−i t K). Its (a,b) component is −i K_ab d_ab^I. -/
def gaugeVariation {N : ℕ} (x : Positions N) (K : Color N) : Scalars N :=
  fun I ↦ Complex.I • bracket K (diagonalScalars x I)

theorem gaugeVariation_entry {N : ℕ} (x : Positions N) (K : Color N) (I : Fin 6)
    (a b : Fin N) : gaugeVariation x K I a b =
    (-Complex.I*K a b)*(displacement x a b I : ℂ) := by
  simp only [gaugeVariation, bracket, diagonalScalars, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, displacement, Complex.ofReal_sub]
  ring

theorem gaugeVariation_Hermitian {N : ℕ} (x : Positions N) {K : Color N} (hK : K.IsHermitian) :
    HermitianScalars (gaugeVariation x K) := by
  intro I
  change (Complex.I • bracket K (diagonalScalars x I))ᴴ = _
  simp [gaugeVariation, Matrix.conjTranspose_smul, bracket_skew hK (diagonalScalars_hermitian x I)]

theorem gaugeVariation_in_kernel {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N) (K : Color N) :
    quadraticCoefficient g x (gaugeVariation x K) = 0 :=
  (Hessian_kernel_iff hg x _).mpr fun a b _ ↦
    ⟨-Complex.I*K a b,fun I ↦ gaugeVariation_entry x K I a b⟩

/-- Along massless fluctuations supported in the coincident-color
centralizer, all quadratic and cubic terms vanish *exactly*. What
remains is the full quartic potential for the residual nonabelian blocks,
not a postulate that their potential vanishes. -/
theorem collision_quartic_exact {N : ℕ} (g : ℝ) (x : Positions N) {Y : Scalars N}
    (hY : HermitianScalars Y) (block : ∀ I a b, x a ≠ x b → Y I a b = 0) (t : ℝ) :
    scalarPotential g (shiftedScalars x Y t) = t^4 * scalarPotential g Y := by
  have hc (I J : Fin 6) : Commute (diagonalScalars x I) (Y J) :=
    (diagonal_centralizer_iff x (Y J)).mpr (block J) I
  have hz (I J : Fin 6) : linearBracket x Y I J = 0 := by
    simp only [linearBracket, bracket, (hc I J).eq, (hc J I).eq, sub_self, add_zero]
  rw [scalarPotential_shift_exact g x hY t, scalarPotential_eq_HS g hY]
  simp only [residualCoefficient, hz, zero_add, frobeniusSq_real_smul, ← Finset.mul_sum]
  ring

#print axioms Hessian_kernel_iff
#print axioms gaugeVariation_in_kernel
#print axioms collision_quartic_exact
end AdS5CFT4.Moduli
