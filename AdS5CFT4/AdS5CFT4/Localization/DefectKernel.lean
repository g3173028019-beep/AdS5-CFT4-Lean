import AdS5CFT4.Localization.PlanarDefect
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-! # Fourier normalization of the displacement two-point function
Compute the Abel inverse transform of |k|³ with the convention
(2π)⁻¹∫ exp(iks) dk. By evenness it is π⁻¹ Re ∫₀∞ k³ exp[(-η+is)k] dk.
The result away from s=0 is 6/(π s⁴), with no assertion about contact
terms at s=0. No tabulated Fourier transform is assumed. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WavyLine

def lap (A : ℂ) (n : ℕ) (x : ℝ) := (x:ℂ)^n*Complex.exp (A*x)
def laplace (A : ℂ) (n : ℕ) := ∫ x in Ioi (0:ℝ), lap A n x

theorem lap_norm (A : ℂ) (n : ℕ) {x : ℝ} (hx : 0≤x) :
    ‖lap A n x‖ = x^n*Real.exp (A.re*x) := by
  simp [lap,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_nonneg hx]

theorem lap_infinity {A : ℂ} (hA : A.re<0) (n : ℕ) :
    Tendsto (lap A n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (-A.re) (neg_pos.mpr hA)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [lap_norm A n hx]

theorem lap_integrable {A : ℂ} (hA : A.re<0) (n : ℕ) : IntegrableOn (lap A n) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(n:ℝ))
    (by have := Nat.cast_nonneg (α:=ℝ) n; linarith) (by norm_num) (neg_pos.mpr hA)
  apply H.mono' (by fun_prop [lap])
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  simp [lap_norm A n (le_of_lt hx)]

theorem lap_deriv (A : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (lap A (n+1)) (((n+1:ℕ):ℂ)*lap A n x+A*lap A (n+1) x) x := by
  have h : HasDerivAt (fun t : ℝ ↦ (t:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
  apply ((h.fun_pow (n+1)).fun_mul (h.const_mul A).cexp).congr_deriv
  simp [lap];ring

theorem lap_recurrence {A : ℂ} (hA : A.re<0) (n : ℕ) :
    ((n+1:ℕ):ℂ)*laplace A n + A*laplace A (n+1) = 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ))
    (fun x _ ↦ lap_deriv A n x)
    (((lap_integrable hA n).const_mul ((n+1:ℕ):ℂ)).add ((lap_integrable hA (n+1)).const_mul A))
    (lap_infinity hA (n+1))
  rw [integral_add ((lap_integrable hA n).const_mul ((n+1:ℕ):ℂ))
    ((lap_integrable hA (n+1)).const_mul A),integral_const_mul,integral_const_mul] at h
  simpa [laplace,lap] using h

theorem lap_exact {A : ℂ} (hA : A.re<0) (n : ℕ) :
    laplace A n = (n.factorial:ℂ)/(-A)^(n+1) := by
  have hn : A≠0 := fun h ↦ by simp [h] at hA
  induction n with
  | zero =>
    simp [laplace,lap,integral_exp_mul_complex_Ioi hA 0,div_eq_mul_inv]
  | succ n ih =>
    have h := lap_recurrence hA n
    rw [ih] at h
    have D : laplace A (n+1) = -((n+1:ℕ):ℂ)*((n.factorial:ℂ)/(-A)^(n+1))/A := by
      apply (eq_div_iff hn).mpr;linear_combination h
    rw [D,Nat.factorial_succ,Nat.cast_mul,pow_succ (-A) (n+1)]
    field_simp [hn]

/-- Real inverse Fourier transform per unit positive- and negative-frequency measure. -/
def abelKernel (η s : ℝ) : ℝ :=
  (laplace (-(η:ℂ)+(s:ℂ)*Complex.I) 3).re/π

theorem abel_exact {η : ℝ} (hη : 0<η) (s : ℝ) :
    abelKernel η s = ((6:ℂ)/((η:ℂ)-(s:ℂ)*Complex.I)^4).re/π := by
  unfold abelKernel
  rw [lap_exact (by simpa using neg_lt_zero.mpr hη)]
  norm_num
  congr 3;ring

theorem separated_kernel {s : ℝ} (hs : s≠0) :
    Tendsto (fun η : ℝ ↦ abelKernel η s) (𝓝[>] (0:ℝ)) (𝓝 (6/(π*s^4))) := by
  have hn : (-(s:ℂ)*Complex.I)≠0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs)) Complex.I_ne_zero
  have hc : ContinuousAt (fun η : ℝ ↦ ((6:ℂ)/((η:ℂ)-(s:ℂ)*Complex.I)^4).re/π) 0 := by
    fun_prop (disch := simp_all [neg_mul])
  have h0 : ((6:ℂ)/((0:ℝ)-(s:ℂ)*Complex.I)^4).re/π=6/(π*s^4) := by
    rw [show ((0:ℝ)-(s:ℂ)*Complex.I)^4=(s^4:ℝ) by
      push_cast;rw [zero_sub,show (-(↑s*Complex.I))^4=(↑s*Complex.I)^4 by ring,mul_pow]
      norm_num]
    norm_cast;ring
  have h := hc.continuousWithinAt (s:=Ioi 0)
  rw [ContinuousWithinAt,h0] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (abel_exact hη s).symm

#print axioms separated_kernel
end AdS5CFT4.Localization.WavyLine
