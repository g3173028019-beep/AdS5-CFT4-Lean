import AdS5CFT4.Localization.OneBoxWilsonMassMeasure

/-! Ordinary first and second real mass derivatives of the actual
integrated circular Wilson one-box coefficient. No formal interchange
of singular derivatives, integrals, or all-instanton expansions.
-/
noncomputable section
open Real MeasureTheory Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLocal MassLinear MassHessian MassAction MassWilson

def boxDerivative {N : ℕ} (hN : 0<N) (b : Bool) (t s m : ℝ) : ℝ :=
  -2*m*weightedColour hN b t s m - m^2*weightedColour1 hN b t s m

def boxHessian {N : ℕ} (b : Bool) (t s : ℝ) : ℝ :=
  ∫ x : cartan N,traceCircle b t x*regularHessian (scaled s x) ∂weylMeasure N

theorem rawWilsonBox_mass_deriv {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S0 : s≠0) {m : ℝ} (M : m∈Ioo (-1:ℝ) 1) :
    HasDerivAt (rawWilsonBox (N:=N) b t s) (boxDerivative hN b t s m) m := by
  have H : (rawWilsonBox (N:=N) b t s) =ᶠ[𝓝 m]
      (fun r : ℝ ↦ -r^2*weightedColour hN b t s r) := by
    filter_upwards [Ioo_mem_nhds M.1 M.2] with r R
    exact rawWilsonBox_eq hN b t s S0 (abs_le.mpr ⟨R.1.le,R.2.le⟩)
  apply (((((hasDerivAt_id' m).pow 2).neg).mul
    (weightedColour_d1 hN b t s M)).congr_of_eventuallyEq H).congr_deriv
  unfold boxDerivative
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem weightedColour1_diff {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    DifferentiableAt ℝ (weightedColour1 hN b t s) 0 := by
  have M : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have R := HasDerivAt.fun_sum (u:=(nonemptySubsets N).attach) (fun (S : (nonemptySubsets N)) _ ↦
    (((subCoeff_smooth S.val).differentiable_deriv_two 0).hasDerivAt.mul
      (V_derivative (subsetTest hN b t s S.val (chosen_nonempty S.property)) s M)).add
    (((subCoeff_smooth S.val).differentiable (by norm_num) 0).hasDerivAt.mul
      (V1_derivative_zero (subsetTest hN b t s S.val (chosen_nonempty S.property)) s)))
  exact R.differentiableAt

theorem boxDerivative_d0 {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    HasDerivAt (boxDerivative hN b t s) (boxHessian (N:=N) b t s) 0 := by
  have M : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have D := ((((hasDerivAt_id' (0:ℝ)).const_mul (-2)).mul
    (weightedColour_d1 hN b t s M))).sub
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul (weightedColour1_diff hN b t s).hasDerivAt)
  apply D.congr_deriv
  simp
  simpa [boxHessian,neg_mul] using weightedColour_zero hN b t s

theorem rawWilsonBox_mass_second {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) (S0 : s≠0) :
    HasDerivAt (deriv (rawWilsonBox (N:=N) b t s)) (boxHessian (N:=N) b t s) 0 := by
  have E : deriv (rawWilsonBox (N:=N) b t s) =ᶠ[𝓝 0] boxDerivative hN b t s := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with m M
    exact (rawWilsonBox_mass_deriv hN b t s S0 M).deriv
  exact (boxDerivative_d0 hN b t s).congr_of_eventuallyEq E

theorem rawWilsonBox_zero {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) (S0 : s≠0) :
    rawWilsonBox (N:=N) b t s 0=0 := by
  rw [rawWilsonBox_eq hN b t s S0 (by norm_num)]
  ring

@[simp] theorem boxDerivative_zero {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    boxDerivative hN b t s 0=0 := by simp [boxDerivative]

#print axioms rawWilsonBox_mass_deriv
#print axioms rawWilsonBox_mass_second
end AdS5CFT4.Localization.OneBox
