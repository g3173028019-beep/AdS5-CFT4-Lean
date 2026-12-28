import AdS5CFT4.Localization.MassEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Actual mass Hessian of the perturbative round-sphere partition integral
The logarithm is differentiated *after* performing the Weyl average.
Two dominated differentiations use a common cutoff-independent Gaussian
envelope. The external N=2* localization and SUSY Ward statements are not
assumptions of the equality of finite-dimensional integrals below. -/
open MeasureTheory Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassHessian
open MassKernel MassAction MassLinear MassEnvelope

def F {N} (s m : ℝ) (x : cartan N) := exp (L s x m)
def F1 {N} (s m : ℝ) (x : cartan N) := F s m x*L1 s x m
def F2 {N} (s m : ℝ) (x : cartan N) := F s m x*((L1 s x m)^2+L2 s x m)
def Z (N : ℕ) (s m : ℝ) := ∫ x,F s m x ∂weylMeasure N
def Z1 (N : ℕ) (s m : ℝ) := ∫ x,F1 s m x ∂weylMeasure N
def response (N : ℕ) (s : ℝ) := (∫ x,insert s x ∂weylMeasure N)/partition N

@[fun_prop] theorem continuous_ell : Continuous ell := continuous_iff_continuousAt.mpr (fun x ↦(ell_deriv x).continuousAt)
@[fun_prop] theorem continuous_slope : Continuous slope := continuous_iff_continuousAt.mpr (fun x ↦(slope_deriv x).continuousAt)
@[fun_prop] theorem m_kernel : Measurable kernel := measurable_kernel
private theorem m0 (N : ℕ) (s m : ℝ) : Measurable (F (N:=N) s m) := by unfold F L gap;fun_prop
private theorem m1 (N : ℕ) (s m : ℝ) : Measurable (F1 (N:=N) s m) := by unfold F1 L1 gap;apply (m0 N s m).mul;fun_prop
private theorem m2 (N : ℕ) (s m : ℝ) : Measurable (F2 (N:=N) s m) := by unfold F2 L1 L2 gap;apply (m0 N s m).mul;fun_prop

theorem d0 {N} (s : ℝ) (x : cartan N) (m : ℝ) : HasDerivAt (fun z ↦F s z x) (F1 s m x) m := (first s x m).exp
theorem d1 {N} (s : ℝ) (x : cartan N) (m : ℝ) : HasDerivAt (fun z ↦F1 s z x) (F2 s m x) m := by
  apply ((d0 s x m).fun_mul (second s x m)).congr_deriv
  unfold F1 F2;ring

private theorem envelope {N} (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) :
    ‖F s m x‖≤dom s x ∧ ‖F1 s m x‖≤dom s x ∧ ‖F2 s m x‖≤dom s x := by
  let A := exp (E s x)
  have P := E_pos s x
  have O : 1≤A := by simpa [A] using Real.exp_le_exp.mpr P.le
  have Q : E s x≤A := by linarith [Real.add_one_le_exp (E s x)]
  have B := (bound0 s x hm)
  have F0 : |F s m x|≤A := by unfold F;rw [abs_of_pos (exp_pos _)];apply Real.exp_le_exp.mpr;exact (le_abs_self _).trans B
  have B1 := (bound1 s x hm).trans Q
  have B2 := (bound2 s x hm).trans Q
  have A2 : A≤A^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr O) (le_trans zero_le_one O)]
  have A3 : A^2≤A^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr O) (sq_nonneg A)]
  have E3 : dom s x=2*A^3 := by rw [dom,show 3*E s x=(3:ℕ)*E s x by norm_num,Real.exp_natCast_mul]
  rw [E3];simp only [norm_eq_abs,F1,F2,abs_mul]
  refine ⟨by linarith,?_,?_⟩
  · have H := mul_le_mul F0 B1 (abs_nonneg _) (by positivity : 0≤A)
    nlinarith only [H,A3,sq_nonneg A]
  · have T := (abs_add_le ((L1 s x m)^2) (L2 s x m)).trans (add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg _) B1 2) B2)
    have H := mul_le_mul F0 T (abs_nonneg _) (by positivity : 0≤A)
    nlinarith only [H,A3]

theorem dZ (N : ℕ) (s : ℝ) {m : ℝ} (hm : m∈Ioo (-1:ℝ) 1) : HasDerivAt (Z N s) (Z1 N s m) m := by
  have hI := integrable_dom N s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z ↦(m0 N s z).aestronglyMeasurable))
    (hI.mono' (m0 N s m).aestronglyMeasurable (Eventually.of_forall (fun x ↦(envelope s x (Ioo_subset_Icc_self hm)).1)))
    (m1 N s m).aestronglyMeasurable (Eventually.of_forall (fun x z hz ↦(envelope s x hz).2.1))
    hI (Eventually.of_forall (fun x z _ ↦d0 s x z))).2

theorem integral_d1 (N : ℕ) (s : ℝ) : HasDerivAt (Z1 N s) (∫ x,insert s x ∂weylMeasure N) 0 := by
  have hI := integrable_dom N s
  have hm : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z ↦(m1 N s z).aestronglyMeasurable))
    (hI.mono' (m1 N s 0).aestronglyMeasurable (Eventually.of_forall (fun x ↦(envelope s x (Ioo_subset_Icc_self hm)).2.1)))
    (m2 N s 0).aestronglyMeasurable (Eventually.of_forall (fun x z hz ↦(envelope s x hz).2.2))
    hI (Eventually.of_forall (fun x z _ ↦d1 s x z))).2
  unfold Z1
  simpa only [F2,F,L_zero,L1_zero,L2_zero,Real.exp_zero,zero_pow (by decide : 2≠0),zero_add,one_mul] using D

@[simp] theorem Z_zero (N : ℕ) (s : ℝ) : Z N s 0=partition N := by
  simp only [Z,F,L_zero,Real.exp_zero];exact measure_one N
@[simp] theorem Z1_zero (N : ℕ) (s : ℝ) : Z1 N s 0=0 := by simp [Z1,F1]
/-- The measured log-Z''(0), not the Hessian of a surrogate integrand. -/
theorem log_mass_hessian (N : ℕ) (s : ℝ) : deriv (deriv (fun m ↦log (Z N s m))) 0=response N s := by
  have hm : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have D := dZ N s hm
  have P : Z N s 0≠0 := by rw [Z_zero];exact (partition_pos N).ne'
  have E : (deriv (fun m ↦log (Z N s m))) =ᶠ[𝓝 0] (fun m ↦Z1 N s m/Z N s m) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2,D.continuousAt.eventually_ne P] with m H A
    exact ((dZ N s H).log A).deriv
  rw [E.deriv_eq,((integral_d1 N s).fun_div D P).deriv,Z1_zero,Z_zero,response]
  field_simp [(partition_pos N).ne'] <;> ring
#print axioms log_mass_hessian
/-- The same real, integrable envelope also controls bounded instanton insertions. -/
theorem insertion_envelope {N} (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) :
    ‖F s m x‖≤dom s x ∧ ‖F1 s m x‖≤dom s x ∧ ‖F2 s m x‖≤dom s x := envelope s x hm

theorem insertion_meas (N : ℕ) (s m : ℝ) : Measurable (F (N:=N) s m) ∧ Measurable (F1 (N:=N) s m) ∧ Measurable (F2 (N:=N) s m) :=
  ⟨m0 N s m,m1 N s m,m2 N s m⟩
end AdS5CFT4.Localization.MassHessian
