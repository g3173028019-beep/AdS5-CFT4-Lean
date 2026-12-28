import AdS5CFT4.Localization.FermiSpectrum
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Polynomial envelopes on the unbounded positive half-line
Compact limiting support is not imposed on the finite Gaussian spectrum.
An arbitrarily high extra power pays for both polynomial and true log
tails outside the approximation interval and is negligible on the
independently known compact limiting spectrum. -/
open Real Set Finset Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum

private def coeffMass (p : ℝ[X]) (R : ℝ) :=
  ∑ k∈range (p.natDegree+1), |p.coeff k| * R^k

private theorem poly_growth (p : ℝ[X]) {R z : ℝ} (hR : 0<R) (hz : R≤z) (m : ℕ)
    (hm : p.natDegree≤m) : |p.eval z|≤coeffMass p R*(z/R)^m := by
  rw [Polynomial.eval_eq_sum_range,coeffMass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum _)
  intro k hk
  have h := pow_le_pow_right₀ ((one_le_div hR).2 hz) ((mem_range_succ_iff.mp hk).trans hm)
  rw [abs_mul,abs_of_nonneg (pow_nonneg (hR.le.trans hz) k)]
  have ez : z^k=R^k*(z/R)^k := by rw [←mul_pow];field_simp
  rw [ez,←mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- At z≥0 the two envelopes hold globally; only the gap of the envelopes
is small on [0,B]. In particular no false finite-N eigenvalue cutoff. -/
theorem log_envelope {B y ε : ℝ} (hB : 0<B) (hy : 0≤y) (hε : 0<ε) :
    ∃ p q : ℝ[X], (∀ z, 0≤z → p.eval z≤log (1+y*z) ∧ log (1+y*z)≤q.eval z) ∧
      ∀ z∈Icc 0 B,q.eval z-p.eval z≤4*ε := by
  let R := 2*B
  have hR : 0<R := by dsimp [R];positivity
  have hB' : B<R := by unfold R;linarith
  obtain ⟨p,approx⟩ := exists_polynomial_near_of_continuousOn 0 R (fun z ↦ log (1+y*z))
    (by apply (ContinuousOn.log _ _);fun_prop;intro z hz;exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy hz.1)).ne')
    ε hε
  let K := coeffMass p R+y*R
  have cm : 0≤coeffMass p R := sum_nonneg (fun i _ ↦ by positivity)
  have hk : 0≤K := add_nonneg cm (mul_nonneg hy hR.le)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB.le hR.le) ((div_lt_one hR).mpr hB')).const_mul K
  simp only [mul_zero] at hlim
  obtain ⟨m,hm,hsmall⟩ : ∃ m, max 1 p.natDegree≤m ∧ K*(B/R)^m≤ε := by
    have H := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 p.natDegree))).exists
    obtain ⟨m,lt,ge⟩ := H;exact ⟨m,ge,lt.le⟩
  let gap : ℝ[X] := C ε + C K*(C R⁻¹*X)^m
  have ev (z : ℝ) : gap.eval z=ε+K*(z/R)^m := by simp only [gap,eval_add,eval_C,eval_mul,eval_pow,eval_X];rw [div_eq_mul_inv,mul_comm R⁻¹ z]
  have loev (z : ℝ) : (p-gap).eval z=p.eval z-(ε+K*(z/R)^m) := by rw [eval_sub,ev]
  have hiev (z : ℝ) : (p+gap).eval z=p.eval z+(ε+K*(z/R)^m) := by rw [eval_add,ev]
  refine ⟨p-gap,p+gap,?_,?_⟩
  · intro z hz
    rw [loev,hiev]
    have hterm : 0≤K*(z/R)^m := by positivity
    by_cases small : z≤R
    · have h := abs_lt.mp (approx z ⟨hz,small⟩);constructor <;> linarith
    · have big := le_of_not_ge small
      have eg := poly_growth p hR big m ((le_max_right ..).trans hm)
      have f0 := log_nonneg (show 1≤1+y*z by nlinarith [mul_nonneg hy hz])
      have f1 := log_le_sub_one_of_pos (show 0<1+y*z by positivity)
      have Y : y*z ≤ y*R*(z/R)^m := by
        have pow := pow_le_pow_right₀ ((one_le_div hR).2 big) ((le_max_left ..).trans hm)
        simp only [pow_one] at pow
        apply (show y*z=y*R*(z/R) by field_simp).le.trans (mul_le_mul_of_nonneg_left pow (by positivity))
      have ap := abs_le.mp eg
      dsimp [K] at *
      rw [add_mul]
      constructor <;> linarith [mul_nonneg cm (pow_nonneg (div_nonneg hz hR.le) m),
        mul_nonneg (mul_nonneg hy hR.le) (pow_nonneg (div_nonneg hz hR.le) m)]
  · intro z hz
    rw [hiev,loev]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hz.1 hR.le)
      (div_le_div_of_nonneg_right hz.2 hR.le) m) hk
    linarith

#print axioms log_envelope
end AdS5CFT4.Localization.FermiSpectrum
