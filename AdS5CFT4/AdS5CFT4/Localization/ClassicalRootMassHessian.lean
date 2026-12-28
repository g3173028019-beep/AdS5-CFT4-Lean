import AdS5CFT4.Localization.ClassicalRootMassEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Hessian of the actual B/C/D finite-rank S⁴ partition integral
The same two derivative exchanges as the SU Cartan case are verified
on the parity-weighted Gaussian measure and on the literal signed
root list, not on an effective single-particle potential. -/
open MeasureTheory Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassLinear

def F {N} (k:ℕ)(s m:ℝ)(x:cartan N):=exp (L k s x m)
def F1 {N} (k:ℕ)(s m:ℝ)(x:cartan N):=F k s m x*L1 k s x m
def F2 {N} (k:ℕ)(s m:ℝ)(x:cartan N):=F k s m x*((L1 k s x m)^2+L2 k s x m)
def Z (N k:ℕ)(s m:ℝ):=∫x,F k s m x ∂rootMeasure N (parity k)
def Z1 (N k:ℕ)(s m:ℝ):=∫x,F1 k s m x ∂rootMeasure N (parity k)
def response (N k:ℕ)(s:ℝ):=(∫x,insert k s x ∂rootMeasure N (parity k))/rootPartition N (parity k)

private theorem m0 (N k:ℕ)(s m:ℝ):Measurable (F (N:=N) k s m):=(measurableL k s m).exp
private theorem m1 (N k:ℕ)(s m:ℝ):Measurable (F1 (N:=N) k s m):=
  (m0 N k s m).mul (measurableL1 k s m)
private theorem m2 (N k:ℕ)(s m:ℝ):Measurable (F2 (N:=N) k s m):=
  (m0 N k s m).mul (((measurableL1 k s m).pow_const 2).add (measurableL2 k s m))

theorem d0 {N} (k:ℕ) (s : ℝ) (x : cartan N) (m : ℝ) : HasDerivAt (fun z ↦F k s z x) (F1 k s m x) m := (first k s x m).exp
theorem d1 {N} (k:ℕ) (s : ℝ) (x : cartan N) (m : ℝ) : HasDerivAt (fun z ↦F1 k s z x) (F2 k s m x) m := by
  apply ((d0 k s x m).fun_mul (second k s x m)).congr_deriv
  unfold F1 F2;ring

private theorem envelope {N} (k:ℕ)(K:k≤2) (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) :
    ‖F k s m x‖≤dom k s x ∧ ‖F1 k s m x‖≤dom k s x ∧ ‖F2 k s m x‖≤dom k s x := by
  let A := exp (E k s x)
  have P := E_pos k s x
  have O : 1≤A := by simpa [A] using Real.exp_le_exp.mpr P.le
  have Q : E k s x≤A := by linarith [Real.add_one_le_exp (E k s x)]
  have B := (bound0 k K s x hm)
  have F0 : |F k s m x|≤A := by unfold F;rw [abs_of_pos (exp_pos _)];apply Real.exp_le_exp.mpr;exact (le_abs_self _).trans B
  have B1 := (bound1 k K s x hm).trans Q
  have B2 := (bound2 k K s x hm).trans Q
  have A2 : A≤A^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr O) (le_trans zero_le_one O)]
  have A3 : A^2≤A^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr O) (sq_nonneg A)]
  have E3 : dom k s x=2*A^3 := by rw [dom,show 3*E k s x=(3:ℕ)*E k s x by norm_num,Real.exp_natCast_mul]
  rw [E3];simp only [norm_eq_abs,F1,F2,abs_mul]
  refine ⟨by linarith,?_,?_⟩
  · have H := mul_le_mul F0 B1 (abs_nonneg _) (by positivity : 0≤A)
    nlinarith only [H,A3,sq_nonneg A]
  · have T := (abs_add_le ((L1 k s x m)^2) (L2 k s x m)).trans (add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg _) B1 2) B2)
    have H := mul_le_mul F0 T (abs_nonneg _) (by positivity : 0≤A)
    nlinarith only [H,A3]

theorem dZ (N k : ℕ) (K:k≤2) (s : ℝ) {m : ℝ} (hm : m∈Ioo (-1:ℝ) 1) : HasDerivAt (Z N k s) (Z1 N k s m) m := by
  have hI := integrable_dom N k s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z ↦(m0 N k s z).aestronglyMeasurable))
    (hI.mono' (m0 N k s m).aestronglyMeasurable (Eventually.of_forall (fun x ↦(envelope k K s x (Ioo_subset_Icc_self hm)).1)))
    (m1 N k s m).aestronglyMeasurable (Eventually.of_forall (fun x z hz ↦(envelope k K s x hz).2.1))
    hI (Eventually.of_forall (fun x z _ ↦d0 k s x z))).2

theorem integral_d1 (N k : ℕ) (K:k≤2) (s : ℝ) : HasDerivAt (Z1 N k s) (∫ x,insert k s x ∂rootMeasure N (parity k)) 0 := by
  have hI := integrable_dom N k s
  have hm : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z ↦(m1 N k s z).aestronglyMeasurable))
    (hI.mono' (m1 N k s 0).aestronglyMeasurable (Eventually.of_forall (fun x ↦(envelope k K s x (Ioo_subset_Icc_self hm)).2.1)))
    (m2 N k s 0).aestronglyMeasurable (Eventually.of_forall (fun x z hz ↦(envelope k K s x hz).2.2))
    hI (Eventually.of_forall (fun x z _ ↦d1 k s x z))).2
  unfold Z1
  simpa only [F2,F,L_zero,L1_zero,L2_zero,Real.exp_zero,zero_pow (by decide : 2≠0),zero_add,one_mul] using D

@[simp] theorem Z_zero (N k : ℕ) (s : ℝ) : Z N k s 0=rootPartition N (parity k) := by
  simp only [Z,F,L_zero,Real.exp_zero];exact measure_mass N (parity k)
@[simp] theorem Z1_zero (N k : ℕ) (s : ℝ) : Z1 N k s 0=0 := by simp [Z1,F1]
/-- The measured log-Z''(0), not the Hessian of a surrogate integrand. -/
theorem log_mass_hessian (N k : ℕ) (K:k≤2) (s : ℝ) : deriv (deriv (fun m ↦log (Z N k s m))) 0=response N k s := by
  have hm : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have D := dZ N k K s hm
  have P : Z N k s 0≠0 := by rw [Z_zero];exact (part_pos N (parity k) (parity_le k)).ne'
  have E : (deriv (fun m ↦log (Z N k s m))) =ᶠ[𝓝 0] (fun m ↦Z1 N k s m/Z N k s m) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2,D.continuousAt.eventually_ne P] with m H A
    exact ((dZ N k K s H).log A).deriv
  rw [E.deriv_eq,((integral_d1 N k K s).fun_div D P).deriv,Z1_zero,Z_zero,response]
  field_simp [(part_pos N (parity k) (parity_le k)).ne'] <;> ring
#print axioms log_mass_hessian
end AdS5CFT4.Localization.ClassicalRootMass
