import AdS5CFT4.Moduli.Collision

/-! Physical Hermitian gauge slice for the full Hessian kernel. All ordered
root polarizations are assembled into a **single Hermitian generator**;
their reversed colors are not treated as independent. The remainder lies
in the unbroken block algebra and carries its exact quartic potential. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped BigOperators Matrix

def rootPolar {N : ℕ} (Y : Scalars N) (a b : Fin N) : ComplexSix := fun I ↦ Y I a b

def rootAmplitude {N : ℕ} (x : Positions N) (Y : Scalars N) (a b : Fin N) : ℂ :=
  longitudinal (displacement x a b) (rootPolar Y a b) / (massSq (displacement x a b) : ℂ)

def gaugeGenerator {N : ℕ} (x : Positions N) (Y : Scalars N) : Color N :=
  Matrix.of fun a b ↦ Complex.I * rootAmplitude x Y a b

theorem flip_displacement {N : ℕ} (x : Positions N) (a b : Fin N) (I : Fin 6) :
    displacement x b a I = - displacement x a b I := by simp [displacement]

theorem flip_massSq {N : ℕ} (x : Positions N) (a b : Fin N) :
    massSq (displacement x b a) = massSq (displacement x a b) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_displacement x a b, neg_sq]

theorem star_root_longitudinal {N : ℕ} (x : Positions N) {Y : Scalars N} (hY : HermitianScalars Y)
    (a b : Fin N) :
    star (longitudinal (displacement x b a) (rootPolar Y b a)) =
      -longitudinal (displacement x a b) (rootPolar Y a b) := by
  simp only [longitudinal, rootPolar, star_sum, star_mul, (hY _).apply a b,
    Complex.star_def, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_displacement x a b, Complex.ofReal_neg]
  ring

theorem star_rootAmplitude {N : ℕ} (x : Positions N) {Y : Scalars N} (hY : HermitianScalars Y)
    (a b : Fin N) : star (rootAmplitude x Y b a) = -(rootAmplitude x Y a b) := by
  rw [rootAmplitude, star_div₀, star_root_longitudinal x hY, flip_massSq x a b]
  simp [rootAmplitude, neg_div]

theorem gaugeGenerator_hermitian {N : ℕ} (x : Positions N) {Y : Scalars N} (hY : HermitianScalars Y) :
    (gaugeGenerator x Y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  change star (Complex.I * rootAmplitude x Y b a) = Complex.I * rootAmplitude x Y a b
  rw [star_mul, star_rootAmplitude x hY]
  simp [mul_comm]

theorem root_amplitude_of_longitudinal {d : RealSix} (hd : d ≠ 0) (c : ℂ) :
    longitudinal d (fun i ↦ c*(d i : ℂ)) / (massSq d : ℂ) = c := by
  have hn : (massSq d : ℂ) ≠ 0 := by exact_mod_cast massSq_ne_of_nonzero hd
  rw [div_eq_iff hn]
  simp only [longitudinal, massSq, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem separated_root_is_actual_gauge {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N)
    {Y : Scalars N} (h0 : quadraticCoefficient g x Y = 0) (a b : Fin N) (hab : x a ≠ x b)
    (I : Fin 6) : Y I a b = gaugeVariation x (gaugeGenerator x Y) I a b := by
  obtain ⟨c,hc⟩ := (Hessian_kernel_iff hg x Y).mp h0 a b hab
  have hd : displacement x a b ≠ 0 := by
    intro h
    apply hab
    funext i
    exact sub_eq_zero.mp (congrFun h i)
  have hp : rootPolar Y a b = fun i ↦ c*(displacement x a b i : ℂ) := funext hc
  rw [gaugeVariation_entry, hc]
  change _ = (-Complex.I*(Complex.I*rootAmplitude x Y a b))*_
  rw [rootAmplitude, hp, root_amplitude_of_longitudinal hd]
  simp [← mul_assoc]

def residualBlock {N : ℕ} (x : Positions N) (Y : Scalars N) : Scalars N :=
  fun I ↦ Y I - gaugeVariation x (gaugeGenerator x Y) I

/-- Complete physical decomposition of the Hessian kernel: one allowed
unitary gauge generator plus Hermitian unbroken-block fluctuations, at
every stratum of the joint scalar space. -/
theorem physical_kernel_slice {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N)
    {Y : Scalars N} (hY : HermitianScalars Y) (h0 : quadraticCoefficient g x Y = 0) :
    ∃ (K : Color N) (R : Scalars N), K.IsHermitian ∧ HermitianScalars R ∧
      (∀ I, Y I = gaugeVariation x K I + R I) ∧
      (∀ I J, Commute (diagonalScalars x J) (R I)) := by
  let K := gaugeGenerator x Y
  let R := residualBlock x Y
  have hK : K.IsHermitian := gaugeGenerator_hermitian x hY
  refine ⟨K,R,hK,fun I ↦ (hY I).sub (gaugeVariation_Hermitian x hK I),?_,?_⟩
  · intro I
    change _ = _ + (Y I - _)
    abel
  · intro I
    apply (diagonal_centralizer_iff x (R I)).mpr
    intro a b hab
    change Y I a b - gaugeVariation x (gaugeGenerator x Y) I a b = 0
    exact sub_eq_zero.mpr (separated_root_is_actual_gauge hg x h0 a b hab I)

/-- For distinct positions the residual scalars are literally diagonal;
the formalism does not assert this on a collision stratum. -/
theorem regular_kernel_slice {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N)
    (regular : Function.Injective x) {Y : Scalars N}
    (hY : HermitianScalars Y) (h0 : quadraticCoefficient g x Y = 0) :
    ∃ (K : Color N) (v : Positions N), K.IsHermitian ∧
      ∀ I, Y I = gaugeVariation x K I + diagonalScalars v I := by
  obtain ⟨K,R,hK,hR,hY',hc⟩ := physical_kernel_slice hg x hY h0
  refine ⟨K,fun a I ↦ (R I a a).re,hK,fun I ↦ (hY' I).trans ?_⟩
  congr 1
  ext a b
  by_cases e : a = b
  · subst b
    simpa [diagonalScalars] using ((hR I).coe_re_apply_self a).symm
  · rw [(diagonal_centralizer_iff x (R I)).mp (hc I) a b (fun eq ↦ e (regular eq))]
    simp [diagonalScalars, Matrix.diagonal_apply_ne _ e]

#print axioms physical_kernel_slice
#print axioms regular_kernel_slice
end AdS5CFT4.Moduli
