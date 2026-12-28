import AdS5CFT4.Moduli.D3DoubleSpin
import AdS5CFT4.Moduli.D3SchwingerQuartic

/-! Independent two-field proper-time determinant, including the
degenerate rank-two, zero-field and Euclidean (anti)selfdual backgrounds.
Each magnetized two-plane uses its heat kernel; a zero field is instead
the ordinary two-dimensional free momentum Gaussian. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Filter MeasureTheory Set
open scoped Topology

def planeTrace (B s:ℝ) := if B=0 then freePair s else mkernel |B| s 0 0
theorem plane_trace {s:ℝ} (hs:0<s) (B:ℝ) : planeTrace B s=1/(4*π*s)/shc (B*s) := by
  by_cases h:B=0
  · simp [planeTrace,h,freePair_value hs,shc_zero]
  have nz : |B| * s≠0 := mul_ne_zero (abs_ne_zero.mpr h) hs.ne'
  have sa : shc (|B| * s)=shc (B*s) := by simpa [abs_mul,abs_of_pos hs] using shc_abs (B*s)
  rw [←sa,shc_value nz]; simp [planeTrace,h,mkernel,amp]
  field_simp <;> ring

def twoRoot (M a b z:ℝ) := ∫ s in Ioi (0:ℝ),exp (-(M^2)*s)*planeTrace (a*z) s*
    planeTrace (b*z) s*doubleTrace (a*z*s) (b*z*s)/s

attribute [local fun_prop] shc_cont
theorem double_form_cont (a b:ℝ) : Continuous (doubleForm a b) := by
  have pos (u:ℝ) : 0<shc u := lt_of_lt_of_le zero_lt_one (shc_bounds u).1
  have cn : Continuous (fun t:ℝ↦shc ((a+b)*t/2)^2*shc ((a-b)*t/2)^2) := by fun_prop
  have cd : Continuous (fun t:ℝ↦shc (a*t)*shc (b*t)) := by fun_prop
  exact cn.div cd (fun t↦(mul_pos (pos _) (pos _)).ne')

theorem double_form_zero (a b:ℝ) : doubleForm a b 0=1 := by simp [doubleForm,shc_zero]

theorem double_form_bound (a b t:ℝ) :
    0≤doubleForm a b t ∧ doubleForm a b t≤exp ((|a+b|+|a-b|)*|t|) := by
  have one (u:ℝ) := (shc_bounds u).1
  have pos (u:ℝ) : 0<shc u := lt_of_lt_of_le zero_lt_one (one _)
  have pp (u:ℝ) := pow_le_pow_left₀ (pos u).le (shc_bounds u).2 2
  unfold doubleForm
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (pos _) (pos _)).le,?_⟩
  calc
    _ ≤ shc ((a+b)*t/2)^2*shc ((a-b)*t/2)^2 :=
      div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one _) (one _))
    _ ≤ (exp |(a+b)*t/2|)^2*(exp |(a-b)*t/2|)^2 :=
      mul_le_mul (pp _) (pp _) (by positivity) (by positivity)
    _ = _ := by rw [← exp_natCast_mul,←exp_natCast_mul,←exp_add]; congr 1; simp [abs_mul,abs_div]; ring

/-- Source-independent Schwinger-limit lemma: the integrable upper
envelope s exp(−m s/2) need not hold at arbitrary finite field. -/
theorem proper_time_limit {m c:ℝ} (hm:0<m) (H:ℝ→ℝ) (cont:Continuous H)
    (H0:H 0=1) (bound:∀t,0≤H t ∧ H t≤exp (c*|t|)) :
    Tendsto (fun z:ℝ↦∫ s in Ioi (0:ℝ),s*exp (-m*s)*H (z*s))
    (𝓝[≠] 0) (𝓝 (1/m^2)) := by
  rw [←first_moment hm]
  have small0 : ∀ᶠ z in 𝓝 (0:ℝ), c*|z|<m/2 := (show ContinuousAt (fun z:ℝ↦c*|z|) 0 by fun_prop)
    (Iio_mem_nhds (show c*|(0:ℝ)|<m/2 by simp; positivity))
  apply tendsto_integral_filter_of_dominated_convergence (fun s↦s*exp (-(m/2)*s))
  · exact Filter.Eventually.of_forall fun z↦(show Continuous (fun s:ℝ↦s*exp (-m*s)*H (z*s)) by fun_prop).aestronglyMeasurable
  · filter_upwards [small0.filter_mono nhdsWithin_le_nhds] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h : 0<s := hs
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (bound _).1)]
    calc
      _ ≤ s*exp (-m*s)*exp (c*|z*s|) := mul_le_mul_of_nonneg_left (bound _).2 (by positivity)
      _ = s*exp ((-m+c*|z|)*s) := by rw [mul_assoc,← exp_add,abs_mul,abs_of_pos h]; congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_right hz h])) h.le
  · exact Integrable.of_integral_ne_zero (by rw [first_moment (show 0<m/2 by positivity)]; positivity)
  · filter_upwards with s
    have p : Continuous (fun z:ℝ↦s*exp (-m*s)*H (z*s)) := by fun_prop
    simpa [H0] using (p.continuousAt (x:=0)).continuousWithinAt.tendsto (s:={0}ᶜ)

theorem double_normalized {z:ℝ} (hz:z≠0) (M a b:ℝ) :
    twoRoot M a b z/z^4 = ((a^2-b^2)^2/(16*π^2))*
      ∫ s in Ioi (0:ℝ),s*exp (-(M^2)*s)*doubleForm a b (z*s) := by
  rw [twoRoot,div_eq_mul_inv,←integral_mul_const,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi; intro s h
  have hs : 0<s := h
  dsimp only
  rw [plane_trace hs,plane_trace hs]
  have rat := true_double_integrand a b (z*s)
  simp only [←mul_assoc] at rat
  calc
    _ = (exp (-(M^2)*s)/(16*π^2*s^3)/z^4)*
        (doubleTrace (a*z*s) (b*z*s)/(shc (a*z*s)*shc (b*z*s))) := by ring
    _ = _ := by rw [rat]; field_simp <;> ring

theorem weak_two_flux {M:ℝ} (hM:0<M) (a b:ℝ) :
    Tendsto (fun z↦twoRoot M a b z/z^4) (𝓝[≠] 0)
      (𝓝 ((a^2-b^2)^2/(16*π^2*M^4))) := by
  have t:=proper_time_limit (show 0<M^2 by positivity) (doubleForm a b)
    (double_form_cont a b) (double_form_zero a b) (double_form_bound a b)
  have p:= t.const_mul ((a^2-b^2)^2/(16*π^2))
  rw [show (a^2-b^2)^2/(16*π^2)*(1/(M^2)^2)=(a^2-b^2)^2/(16*π^2*M^4) by ring] at p
  apply p.congr'; filter_upwards [self_mem_nhdsWithin] with z hz
  exact (double_normalized hz M a b).symm

#print axioms weak_two_flux
end AdS5CFT4.Moduli.Schwinger
