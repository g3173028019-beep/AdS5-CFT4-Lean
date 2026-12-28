import AdS5CFT4.Moduli.D3MagneticKernel
import AdS5CFT4.Moduli.D3SchwingerForm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-loop background-field effective Lagrangian for a complex massive
W multiplet in a constant magnetic field, in conventions q=1 and
D=∂−iA. The proper-time determinant prescription and spin coupling are
the Gaussian one-loop inputs. The sign denotes the Lorentzian magnetic
Lagrangian (minus the Euclidean effective-action density). -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Filter Set
open scoped Topology BigOperators
attribute [local fun_prop] form_cont

def singleRoot (M B : ℝ) := ∫ s in Ioi (0:ℝ),
  exp (-(M^2)*s)*orbitalTrace |B| s*spinTrace (|B| * s)/s

def proper (m B s : ℝ) := s*exp (-m*s)*form (|B| * s)

theorem singleRoot_normalized {B:ℝ} (M:ℝ) (hB:B≠0) :
    singleRoot M B/B^4=(1/(16*π^2))*(∫ s in Ioi (0:ℝ), proper (M^2) B s) := by
  rw [singleRoot,div_eq_mul_inv,←integral_mul_const,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have p : 0<s := hs
  dsimp only
  rw [four_dimensional_heat (abs_pos.mpr hB) p]
  have e := orbit_spin_factor (|B| * s)
  have a : |B|^4=B^4 := by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  unfold proper
  calc
    _ = exp (-(M^2)*s)*(1/(4*π*s)^2)*((|B| * s)/sinh (|B| * s)*spinTrace (|B| * s))/s*(B^4)⁻¹ := by ring
    _ = _ := by rw [e,mul_pow |B| s,a]; field_simp <;> ring

theorem first_moment {m:ℝ} (hm:0<m) :
    (∫ s in Ioi (0:ℝ),s*exp (-m*s))=1/m^2 := by
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=m) (by norm_num) hm
  norm_num [Real.Gamma_nat_eq_factorial] at e
  simpa using e

theorem small_field_bound {m B s : ℝ} (hs:0<s) (h:|B|≤m/4) :
    ‖proper m B s‖ ≤ s*exp (-(m/2)*s) := by
  have p := form_bounds (|B| * s)
  have z := p.1
  unfold proper
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hs.le (exp_pos _).le) z)]
  calc
    _ ≤ s*exp (-m*s)*exp (2*abs (|B| * s)) := mul_le_mul_of_nonneg_left p.2 (by positivity)
    _ = s*exp (-m*s+2*|B| * s) := by rw [mul_assoc,← exp_add,abs_mul,abs_abs,abs_of_pos hs]; congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h hs.le])) hs.le

theorem true_weak_quartic {M:ℝ} (hM:0<M) :
    Tendsto (fun B↦singleRoot M B/B^4) (𝓝[≠] 0) (𝓝 (1/(16*π^2*M^4))) := by
  let m := M^2
  have hm : 0<m := by dsimp [m]; positivity
  have dom : Integrable (fun s:ℝ↦s*exp (-(m/2)*s)) (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [first_moment (show 0<m/2 by positivity)]; positivity)
  have small : ∀ᶠ B in 𝓝[≠] (0:ℝ), |B|≤m/4 := by
    have h0 : ∀ᶠ B in 𝓝 (0:ℝ), |B|<m/4 := continuous_abs.continuousAt (Iio_mem_nhds (show |(0:ℝ)|<m/4 by rw [abs_zero]; positivity))
    exact (h0.mono (fun _ h↦h.le)).filter_mono nhdsWithin_le_nhds
  have lim : Tendsto (fun B:ℝ↦∫ s in Ioi (0:ℝ),proper m B s) (𝓝[≠] 0)
      (𝓝 (∫ s in Ioi (0:ℝ),s*exp (-m*s))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s↦s*exp (-(m/2)*s))
    · exact Filter.Eventually.of_forall fun B↦(show Continuous (proper m B) by unfold proper; fun_prop (disch:=exact form_cont)).aestronglyMeasurable
    · filter_upwards [small] with B h; filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact small_field_bound hs h
    · exact dom
    · filter_upwards with s
      have c : Continuous (fun B↦proper m B s) := by unfold proper; fun_prop (disch:=exact form_cont)
      simpa [proper,form_zero] using (c.continuousAt (x:=0)).continuousWithinAt.tendsto (s:={0}ᶜ)
  rw [first_moment hm] at lim
  have h := lim.const_mul (1/(16*π^2))
  rw [show 1/(16*π^2)*(1/m^2)=1/(16*π^2*M^4) by unfold m; ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  exact (singleRoot_normalized M hB).symm

#print axioms true_weak_quartic
end AdS5CFT4.Moduli.Schwinger
