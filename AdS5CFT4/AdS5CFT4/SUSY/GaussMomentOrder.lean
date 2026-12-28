import AdS5CFT4.SUSY.OrderedGaussSeries

/-! # Positive radial Wronskian coefficients of the equal-weight Gauss seeds
Rather than using termwise inequalities for an antisymmetric expression,
isolate its exact finite-degree increments. They have nonnegative coefficients;
monotonicity then passes to the actual convergent first Euler derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks Filter Finset
open scoped Topology ENNReal

def moment (h r:ℝ) := ∑' n:ℕ,(n:ℝ)*r^n*coeff h n
def momentPrefix (h r:ℝ) (k:ℕ) := ∑ n ∈ range k,(n:ℝ)*r^n*coeff h n

theorem complex_moment {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    HasSum (fun n:ℕ ↦ (((n:ℝ)*r^n*coeff h n:ℝ):ℂ))
      ((r:ℂ)*(slope (gauss h h (2*h))).sum (r:ℂ)) := by
  have hr:‖(r:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r0] using r1
  have rad:‖(r:ℂ)‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖(r:ℂ)‖₊ < 1 from hr)
  have S:=euler_sum (gauss h h (2*h)) (rad.trans_le (gauss_radius _ _ _ (regular hh)))
  convert S using 1; funext n
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,complex_coeff hh];ring

theorem moment_sum {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    HasSum (fun n:ℕ ↦ (n:ℝ)*r^n*coeff h n) (moment h r) := by
  apply Summable.hasSum; exact (Complex.reCLM.hasSum (complex_moment hh r0 r1)).summable

theorem moment_eq_euler {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    (moment h r:ℂ)=(r:ℂ)*(slope (gauss h h (2*h))).sum (r:ℂ) := by
  unfold moment;rw [Complex.ofReal_tsum];exact (complex_moment hh r0 r1).tsum_eq

def jetMinor (L H r:ℝ) := moment H r*series L r-series H r*moment L r
def jetPrefix (L H r:ℝ) (k:ℕ) := momentPrefix H r k*prefixSum L r k-prefixSum H r k*momentPrefix L r k
def increment (L H:ℝ) (k n:ℕ) := ((k:ℝ)-n)*(coeff H k*coeff L n-coeff H n*coeff L k)

theorem jet_increment (L H r:ℝ) (k:ℕ) :
    jetPrefix L H r (k+1)=jetPrefix L H r k+∑ n ∈ range k,increment L H k n*r^(k+n) := by
  calc
    _=jetPrefix L H r k+ ((k:ℝ)*r^k*coeff H k*prefixSum L r k+
      momentPrefix H r k*(r^k*coeff L k) - r^k*coeff H k*momentPrefix L r k -
      prefixSum H r k*((k:ℝ)*r^k*coeff L k)) := by
      simp only [jetPrefix,prefixSum,momentPrefix,sum_range_succ];ring
    _=_ := by
      congr 1
      simp only [prefixSum,momentPrefix,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i hi; unfold increment; rw [pow_add];ring

theorem increment_nonneg {L H:ℝ} (hh:0<L) (lh:L≤H) {k n:ℕ} (hk:n≤k) :
    0 ≤ increment L H k n :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (coeff_minor hh lh hk)

theorem jetPrefix_mono {L H r s:ℝ} (hh:0<L) (lh:L≤H) (r0:0≤r) (rs:r≤s) (k:ℕ) :
    jetPrefix L H r k≤jetPrefix L H s k := by
  induction k with
  | zero => simp [jetPrefix,momentPrefix,prefixSum]
  | succ k ih =>
    rw [jet_increment,jet_increment]
    exact add_le_add ih (sum_le_sum (fun n hn ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ r0 rs _) (increment_nonneg hh lh (mem_range.mp hn).le)))

theorem jetPrefix_lim {L H r:ℝ} (l:0<L) (h:0<H) (r0:0≤r) (r1:r<1) :
    Tendsto (jetPrefix L H r) atTop (𝓝 (jetMinor L H r)) :=
  (((moment_sum h r0 r1).tendsto_sum_nat).mul (real_sum l r0 r1).tendsto_sum_nat).sub
    (((real_sum h r0 r1).tendsto_sum_nat).mul (moment_sum l r0 r1).tendsto_sum_nat)

theorem jetMinor_mono {L H r s:ℝ} (hh:0<L) (lh:L≤H) (r0:0≤r) (rs:r≤s) (s1:s<1) :
    jetMinor L H r≤jetMinor L H s :=
  le_of_tendsto_of_tendsto' (jetPrefix_lim hh (hh.trans_le lh) r0 (rs.trans_lt s1))
    (jetPrefix_lim hh (hh.trans_le lh) (r0.trans rs) s1) (jetPrefix_mono hh lh r0 rs)

theorem series_mono {h r s:ℝ} (hh:0<h) (r0:0≤r) (rs:r≤s) (s1:s<1) : series h r≤series h s :=
  (real_sum hh r0 (rs.trans_lt s1)).summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 rs n) (coeff_pos hh n).le)
    (real_sum hh (r0.trans rs) s1).summable

#print axioms jetMinor_mono
end AdS5CFT4.SUSY.PositiveBlock
