import AdS5CFT4.Localization.SphereYMHeatZero
/-! The literal Poisson coefficient at selected zero lattice offset is the
original heat density's full Cartan Fourier integral, not a separately
assigned instanton fugacity. -/
noncomputable section
open Real Complex MeasureTheory Polynomial Finset Filter
open scoped FourierTransform SchwartzMap
namespace AdS5CFT4.Localization.SphereYMHeat
def fluxOsc (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((-2*π*x*k:ℝ):ℂ)*I)
def fluxChar {N : ℕ} (k : Lattice N) (x : cartan N) : ℂ :=
  ∏ i,fluxOsc (k i) (x i)
def fluxIntegral {N : ℕ} (A : ℝ) (r s : cartan N) (k : Lattice N) : ℂ :=
  ∫x : cartan N,(heatKernel A r s x:ℂ)*fluxChar k x
@[fun_prop] theorem fluxOsc_cont (k : ℤ) : Continuous (fluxOsc k) := by unfold fluxOsc;fun_prop
theorem fluxOsc_norm (k : ℤ) (x : ℝ) : ‖fluxOsc k x‖=1 := by
  simp [fluxOsc,Complex.norm_exp,Complex.mul_re]
theorem flux_char_norm {N : ℕ} (k : Lattice N) (x : cartan N) :
    ‖fluxChar k x‖=1 := by simp [fluxChar,norm_prod,fluxOsc_norm]
theorem osc_row_integrable {A : ℝ} (hA : 0<A) (p : ℝ[X]) (k : ℤ) :
    Integrable (fun x : ℝ ↦ complexSchwartz hA p x*fluxOsc k x) := by
  apply Integrable.mono' (complexSchwartz hA p).integrable.norm
    ((complexSchwartz hA p).continuous.mul (fluxOsc_cont k)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by rw [Pi.mul_apply,norm_mul,fluxOsc_norm,mul_one]
theorem osc_row_actual {A : ℝ} (hA : 0<A) (p : ℝ[X]) (k : ℤ) :
    𝓕 (complexSchwartz hA p) k=∫x : ℝ,complexSchwartz hA p x*fluxOsc k x := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [fluxOsc,smul_eq_mul]
  ring
theorem flux_expand {N : ℕ} {A : ℝ} (hA : 0<A) (r s : cartan N) (k : Lattice N) (x : cartan N) :
    (heatKernel A r s x:ℂ)*fluxChar k x =
      ∑ p : Perm N,∑ q : Perm N,signPair p q*
        ∏ i,complexSchwartz hA (rowPoly r s p q i) (x i)*fluxOsc (k i) (x i) := by
  rw [kernel_expand hA]
  unfold fluxChar
  simp_rw [sum_mul,prod_mul_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  ring
theorem flux_actual {N : ℕ} {A : ℝ} (hA : 0<A) (r s : cartan N) (k : Lattice N) :
    dualCell hA r s 0 k=fluxIntegral A r s k := by
  unfold dualCell fluxIntegral
  simp_rw [flux_expand hA]
  simp only [Pi.zero_apply,AddCircle.coe_zero,AddCircle.fourier_eval_zero,mul_one]
  have L (p q : Perm N) :
      Integrable (fun x : cartan N ↦ signPair p q*
        ∏ i,complexSchwartz hA (rowPoly r s p q i) (x i)*fluxOsc (k i) (x i))
        (Measure.pi (fun _ : Fin N ↦ (volume:Measure ℝ))) := by
    exact (Integrable.fintype_prod (fun i : Fin N ↦ osc_row_integrable hA (rowPoly r s p q i) (k i))).const_mul _
  rw [volume_pi,integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦L p q))]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _ ↦L p q)]
  apply sum_congr rfl;intro q _
  rw [integral_const_mul]
  congr 1
  rw [integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦ (volume:Measure ℝ))
    (fun i : Fin N ↦ fun x : ℝ ↦ complexSchwartz hA (rowPoly r s p q i) x*fluxOsc (k i) x)]
  apply prod_congr rfl;intro i _
  rw [osc_row_actual hA]
#print axioms flux_actual
end AdS5CFT4.Localization.SphereYMHeat
