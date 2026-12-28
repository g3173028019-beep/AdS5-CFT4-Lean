import AdS5CFT4.SUSY.DolanOsborn

/-! # Positive and ordered Gauss coefficients for equal external scalars
Derive reality and positivity of the actual analytic seed from its coefficients.
Their ratio increases with the conformal weight; this total positivity is
stronger than separate positivity and controls the antisymmetric block. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks Filter Finset
open scoped Topology ENNReal

def step (h:ℝ) (n:ℕ) : ℝ := (h+n)^2 / ((n+1:ℝ)*(2*h+n))
def coeff (h:ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => step h n*coeff h n

theorem step_pos {h:ℝ} (hh:0<h) (n:ℕ) : 0<step h n := by unfold step; positivity
theorem coeff_pos {h:ℝ} (hh:0<h) (n:ℕ) : 0<coeff h n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (step_pos hh n) ih

theorem regular {h:ℝ} (hh:0<h) : Regular (2*(h:ℂ)) := by
  intro n h; have e:=congrArg Complex.re h; simp [Complex.mul_re] at e
  linarith [show 0≤(n:ℝ) by positivity]

theorem complex_coeff {h:ℝ} (hh:0<h) (n:ℕ) :
    (coeff h n:ℂ)=(gauss h h (2*h)).coeff n := by
  induction n with
  | zero => norm_num [coeff,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have e:=gauss_step (h:ℂ) h (2*h) (regular hh) n
    have n1:(n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [coeff,step,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,ih]
    rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero n1 (regular hh n))]
    linear_combination -e

/-- The adjacent-coefficient ratio increases with h, including the n=0
constant-to-linear transition. -/
theorem step_mono {L H:ℝ} (hL:0<L) (lh:L≤H) (n:ℕ) : step L n≤step H n := by
  unfold step
  have hH:=hL.trans_le lh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : 0≤(H-L)*(2*H*L+n*(H+L)) := mul_nonneg (sub_nonneg.mpr lh) (by positivity)
  nlinarith [mul_nonneg (show 0≤(n+1:ℝ) by positivity) a]

theorem coeff_ratio {L H:ℝ} (hL:0<L) (lh:L≤H) : Monotone (fun n ↦ coeff H n/coeff L n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [div_le_div_iff₀ (coeff_pos hL _) (coeff_pos hL _)]
  simp only [coeff]
  have a:=step_mono hL lh n
  have h:=mul_le_mul_of_nonneg_right a (mul_nonneg (coeff_pos (hL.trans_le lh) n).le (coeff_pos hL n).le)
  linarith only [show coeff H n*(step L n*coeff L n)≤step H n*coeff H n*coeff L n by convert h using 1 <;> ring]

theorem coeff_minor {L H:ℝ} (hL:0<L) (lh:L≤H) {n m:ℕ} (nm:n≤m) :
    0≤coeff H m*coeff L n-coeff H n*coeff L m :=
  sub_nonneg.mpr ((div_le_div_iff₀ (coeff_pos hL _) (coeff_pos hL _)).mp (coeff_ratio hL lh nm))

def series (h r:ℝ) := ∑' n:ℕ, r^n*coeff h n

theorem complex_sum {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    HasSum (fun n:ℕ ↦ ((r^n*coeff h n:ℝ):ℂ)) ((gauss h h (2*h)).sum (r:ℂ)) := by
  have hr:‖(r:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r0] using r1
  have rad:‖(r:ℂ)‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖(r:ℂ)‖₊ < 1 from hr)
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,complex_coeff hh] using
    powers (gauss h h (2*h)) (rad.trans_le (gauss_radius _ _ _ (regular hh)))

theorem real_sum {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    HasSum (fun n:ℕ ↦ r^n*coeff h n) (series h r) := by
  apply Summable.hasSum
  have z:=Complex.reCLM.hasSum (complex_sum hh r0 r1)
  exact z.summable

theorem complex_series {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    (series h r:ℂ)=(gauss h h (2*h)).sum (r:ℂ) := by
  unfold series; rw [Complex.ofReal_tsum]; exact (complex_sum hh r0 r1).tsum_eq

theorem one_le_series {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) : 1≤series h r := by
  have S:=(real_sum hh r0 r1).summable
  unfold series; simpa only [coeff,pow_zero,one_mul] using S.le_tsum 0 (fun n _ ↦ mul_nonneg (pow_nonneg r0 n) (coeff_pos hh _).le)

theorem real_seed {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) :
    ((r^h*series h r:ℝ):ℂ)=seed 0 0 h r := by
  simp only [Complex.ofReal_mul,Complex.ofReal_cpow r0,complex_series hh r0 r1,seed,add_zero]

#print axioms coeff_minor
#print axioms real_seed
end AdS5CFT4.SUSY.PositiveBlock
