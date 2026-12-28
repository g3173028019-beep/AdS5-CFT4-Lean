import AdS5CFT4.Localization.SphereYMHeatSchwartz
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual absolute products of all finite eigenvalue Fourier factors. -/
noncomputable section
open Finset Real Filter MeasureTheory Complex Asymptotics
open scoped SchwartzMap FourierTransform
namespace AdS5CFT4.Localization.SphereYMHeat

abbrev Lattice (N : ℕ) := Fin N → ℤ

theorem schwartz_summable (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    Summable (fun n : ℤ ↦ ‖f (u+n)‖) := by
  let g := f.compSubConstCLM ℂ (-u)
  have D := (g.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite
  have S := summable_of_isBigO (Real.summable_abs_int_rpow (show 1<(2:ℝ) by norm_num)) D
  apply S.congr
  intro n
  simp [g,Function.comp_def,add_comm]

theorem dual_summable (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    Summable (fun n:ℤ ↦ ‖𝓕 f n * AddCircle.fourier n (u:UnitAddCircle)‖) := by
  have S := schwartz_summable (𝓕 f) 0
  apply S.congr
  intro n
  rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one, zero_add]

theorem pi_summable {R : Type*} [NormedCommRing R] {N : ℕ} (f : Fin N → ℤ → R)
    (H : ∀ i, Summable fun n : ℤ ↦ ‖f i n‖) :
    Summable (fun m : Lattice N ↦ ‖∏ i, f i (m i)‖) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N+1) ↦ ℤ)
    apply e.summable_iff.mp
    have S := (H 0).mul_norm (ih (fun i ↦ f i.succ) (fun i ↦ H i.succ))
    simpa only [Function.comp_def, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using S

theorem pi_tsum {R : Type*} [NormedCommRing R] [CompleteSpace R] {N : ℕ}
    (f : Fin N → ℤ → R) (H : ∀ i, Summable fun n : ℤ ↦ ‖f i n‖) :
    (∑' m : Lattice N, ∏ i, f i (m i)) = ∏ i, ∑' n : ℤ, f i n := by
  induction N with
  | zero => simp
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N+1) ↦ ℤ)
    rw [← e.tsum_eq, Fin.prod_univ_succ]
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← tsum_mul_tsum_of_summable_norm (H 0) (pi_summable (fun i ↦ f i.succ) (fun i ↦ H i.succ)), ih (fun i ↦ f i.succ) (fun i ↦ H i.succ)]

/-- Actual finite multivariate Poisson summation on tensor products of
Schwartz eigenvalue factors. Both multi-index lattice sums converge
absolutely, no formal power-series manipulation. -/
theorem product_Poisson {N : ℕ} (f : Fin N → 𝓢(ℝ,ℂ)) (u : Fin N → ℝ) :
    (∑' m : Lattice N, ∏ i, f i (u i + m i)) =
      ∑' k : Lattice N, ∏ i, 𝓕 (f i) (k i) * AddCircle.fourier (k i) (u i:UnitAddCircle) := by
  rw [pi_tsum _ (fun i ↦ schwartz_summable (f i) (u i)),
      pi_tsum _ (fun i ↦ dual_summable (f i) (u i))]
  exact prod_congr rfl (fun i _ ↦ SchwartzMap.tsum_eq_tsum_fourier (f i) (u i))

#print axioms pi_tsum
#print axioms product_Poisson
end AdS5CFT4.Localization.SphereYMHeat
