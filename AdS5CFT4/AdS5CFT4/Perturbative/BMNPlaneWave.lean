import AdS5CFT4.Perturbative.BMNDiscreteMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # BMN double scaling: gauge vertex vs independent plane-wave oscillator input

On the gauge side use the actual planar two-impurity eigenmode just derived;
with λ' = λ/J², its one-loop shift is λ' times the coefficient below. On the
bulk side the explicitly specified free IIB pp-wave light-cone oscillator input
is ω²=1+λ'm² and one bosonic excitation at each of +m and -m. Comparing
coefficients does not assume or establish all-loop interpolation or genus
corrections. String interactions are not included (strict planar topology). -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Filter Real Complex
open scoped Topology BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def angle (J m : ℕ) : ℝ := Real.pi*m / ((J:ℝ)+1)
def momentum (J m : ℕ) : ℂ := Complex.exp (((2*angle J m:ℝ):ℂ)*Complex.I)

theorem momentum_period (J m : ℕ) : momentum J m ^ (J+1) = 1 := by
  rw [momentum,←Complex.exp_natCast_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I m using 2
  push_cast
  unfold angle
  push_cast
  have h : ((J:ℂ)+1)≠0 := by exact_mod_cast (Nat.succ_ne_zero J)
  field_simp

theorem energy_momentum (J m : ℕ) :
    energy (momentum J m) = ((8*Real.sin (angle J m)^2 : ℝ):ℂ) := by
  rw [energy,momentum,←Complex.exp_neg,←neg_mul,←Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
    Real.cos_two_mul_eq_one_sub]
  push_cast
  ring

theorem physical_fourier_mode (J m : ℕ) :
    (∑ r ∈ Finset.range (J+1), (MvPolynomial.C (phase (momentum J m) r) : Pol ι ℂ) *
       planarH (twoWord r (J-r))) =
      MvPolynomial.C (((8*Real.sin (angle J m)^2:ℝ):ℂ)) * mode J (momentum J m) := by
  rw [←energy_momentum]
  exact planar_eigenmode J (momentum J m) (Complex.exp_ne_zero _) (momentum_period J m)

/-- Dividing λ/(8π²) times the dimensionless energy by λ' after λ=J²λ'.
No assertion is made that a perturbation series is uniformly convergent in J. -/
def gaugeCoefficient (J m : ℕ) : ℝ :=
  (J:ℝ)^2/(8*Real.pi^2)*(8*Real.sin (angle J m)^2)

theorem coefficient_factorized (J m : ℕ) :
    gaugeCoefficient J m =
      (1 - 1 / ((J:ℝ)+1))^2 * (m:ℝ)^2 * (Real.sinc (angle J m))^2 := by
  have hs (x : ℝ) : x * Real.sinc x = Real.sin x := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx];field_simp
  rw [gaugeCoefficient,←hs]
  unfold angle
  have hJ : (J:ℝ)+1≠0 := by positivity
  field_simp [Real.pi_ne_zero,hJ]
  ring

theorem gauge_BMN_limit (m : ℕ) :
    Tendsto (fun J : ℕ => gaugeCoefficient J m) atTop (𝓝 ((m:ℝ)^2)) := by
  have t : Tendsto (fun J : ℕ => 1/((J:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have u : Tendsto (fun J => angle J m) atTop (𝓝 0) := by
    simpa [angle,div_eq_mul_inv] using t.const_mul (Real.pi*m)
  have v : Tendsto (fun J => Real.sinc (angle J m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp u
  simp_rw [coefficient_factorized]
  simpa using (((tendsto_const_nhds (x:=1)).sub t).pow 2).mul
    (tendsto_const_nhds (x:=(m:ℝ)^2)) |>.mul (v.pow 2)

/-- String input: the positive frequency of a free massive plane-wave oscillator,
in μ=1 light-cone units. The ±m occupations satisfy level matching and
the two bosonic oscillator energies add over the vacuum. -/
def stringPair (m : ℕ) (g : ℝ) : ℝ := 2 * Real.sqrt (1+g*(m:ℝ)^2)

theorem oscillator_shell (m : ℕ) {g : ℝ} (hg : 0 ≤ 1+g*(m:ℝ)^2) :
    (Real.sqrt (1+g*(m:ℝ)^2))^2=1+g*(m:ℝ)^2 := Real.sq_sqrt hg

theorem stringPair_linear (m : ℕ) : HasDerivAt (stringPair m) ((m:ℝ)^2) 0 := by
  have a : HasDerivAt (fun g : ℝ => 1+g*(m:ℝ)^2) ((m:ℝ)^2) 0 := by
    have d : HasDerivAt (fun g : ℝ => g*(m:ℝ)^2) ((m:ℝ)^2) 0 := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const ((m:ℝ)^2)
    exact d.const_add 1
  have b := (a.sqrt (by simp)).const_mul 2
  unfold stringPair
  convert b using 1 <;> norm_num <;> ring

/-- The gauge-theory coefficient computed from the actual color-derived
two-impurity mode converges to the *independently* computed string derivative. -/
theorem oneLoop_ppWave_match (m : ℕ) :
    Tendsto (fun J : ℕ => gaugeCoefficient J m) atTop (𝓝 (deriv (stringPair m) 0)) := by
  rw [(stringPair_linear m).deriv]
  exact gauge_BMN_limit m

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.physical_fourier_mode
#print axioms AdS5CFT4.Perturbative.BMN.oneLoop_ppWave_match
