import AdS5CFT4.SUSY.BoxPolylog
import AdS5CFT4.SUSY.BoxKelvin

/-! # The actual Li₂/log formula equals the real Feynman graph
The left side is the original real Euclidean scalar box, the right side
two genuine holomorphic primitives evaluated at the conjugate spacetime
roots. In the exterior use the proved Kelvin transformation of this same
graph, not an uncontrolled analytic continuation of principal logarithms.
-/
open Real Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly
open Localization.BoxRadial Localization.BoxAngular Localization.BoxParameter

def root (r θ:ℝ) : ℂ := ⟨r*cos θ,r*sin θ⟩

theorem root_norm {r:ℝ} (r0:0≤r) (θ:ℝ) : ‖root r θ‖=r := by
  have S := Complex.sq_norm (root r θ)
  rw [Complex.normSq_apply] at S
  change ‖root r θ‖^2=(r*cos θ)*(r*cos θ)+(r*sin θ)*(r*sin θ) at S
  have T : ‖root r θ‖^2=r^2 := by linear_combination S + r^2*(sin_sq_add_cos_sq θ)
  nlinarith only [T,norm_nonneg (root r θ),r0]

theorem denominator (r θ t:ℝ) : (1-root r θ*t)*(1-(conj (root r θ))*t)=(D (r*t) θ:ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im, Complex.conj_re,Complex.conj_im,Complex.sub_im,Complex.one_im,Complex.mul_im,mul_zero,zero_mul,add_zero,sub_zero,zero_sub,root,D]
    linear_combination (r*t)^2*(sin_sq_add_cos_sq θ)
  · simp only [Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.one_re,Complex.mul_re,mul_zero,zero_mul,add_zero,sub_zero,zero_sub,root]
    ring

theorem ki {r:ℝ} {z:ℂ} (r0:0<r) (r1:r<1) (hz:‖z‖<1) : Integrable (kernel r z) μ := by
  let C:=‖z‖/(1-‖z‖)
  apply ((wi r 0).norm.const_mul C).mono' (by unfold kernel;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have b : ‖z*(t:ℂ)‖≤‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le
  have h:1-‖z‖≤‖1-z*(t:ℂ)‖ := by
    have H:=norm_sub_norm_le (1:ℂ) (z*t)
    rw [norm_one] at H;linarith only [H,b]
  have dv:‖z‖/‖1-z*t‖≤C := div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hz) h
  rw [kernel,norm_mul,norm_div,Complex.norm_real]
  convert mul_le_mul_of_nonneg_right dv (norm_nonneg (-Real.log r-Real.log t)) using 1
  simp [w,powF,logF,sub_eq_add_neg]

theorem antisymmetric {r:ℝ} (r0:0<r) (r1:r<1) (θ:ℝ) :
    (root r θ-conj (root r θ))*(smallBox r θ:ℂ)=
      2*(primitive r (root r θ)-primitive r (conj (root r θ))) := by
  let z:=root r θ
  have Z:‖z‖<1 := (root_norm r0.le θ).trans_lt r1
  have B:‖conj z‖<1 := by simpa using Z
  have O : (∫ t,(param r θ t:ℂ) ∂μ)=Complex.ofReal (smallBox r θ) := integral_ofReal
  rw [←O,←integral_const_mul,←integral_kernel r0 r1 Z,←integral_kernel r0 r1 B,
    ←integral_sub (ki r0 r1 Z) (ki r0 r1 B),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have A:0<r*t:=mul_pos r0 ht.1
  have rt:r*t<1 := (mul_lt_mul_of_pos_left ht.2 r0).trans_le (by simpa using r1.le)
  have nz:(D (r*t) θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (den_pos A.le rt θ).ne'
  have H := denominator r θ t
  change (1-z*t)*(1-conj z*t)=(D (r*t) θ:ℂ) at H
  have A':1-z*t≠0 := left_ne_zero_of_mul (H ▸ nz)
  have B':1-conj z*t≠0 := right_ne_zero_of_mul (H ▸ nz)
  change (z-conj z)*(param r θ t:ℂ)=2*(kernel r z t-kernel r (conj z) t)
  unfold param kernel;push_cast
  rw [←H];field_simp [A',B'];ring

/-- In the open angular interval division by z−z̄ is genuine, whereas
the collinear value is the finite parameter integral rather than 0/0. -/
theorem actual_dilog {r θ:ℝ} (r0:0<r) (r1:r<1) (θ0:0<θ) (θπ:θ<π) :
    (smallBox r θ:ℂ)=2*(primitive r (root r θ)-primitive r (conj (root r θ))) /
      (root r θ-conj (root r θ)) := by
  have Z : root r θ-conj (root r θ)≠0 := by
    intro bad
    have :=congrArg Complex.im bad
    simp [root] at this
    exact this.elim r0.ne' (sin_pos_of_pos_of_lt_pi θ0 θπ).ne'
  apply (eq_div_iff Z).2;rw [mul_comm];exact antisymmetric r0 r1 θ

#print axioms actual_dilog
end AdS5CFT4.SUSY.BoxPoly
