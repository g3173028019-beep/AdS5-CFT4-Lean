import AdS5CFT4.SUSY.PositiveGaussKernels

/-! # Positivity survives antisymmetrizing the actual two Gauss series
Use finite shapes before taking the convergent analytic limit. The increments
of the determinant split into products of two ordered 2×2 minors. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open Filter Finset
open scoped Topology

def prefixSum (h x:ℝ) (k:ℕ) : ℝ := ∑ n ∈ range k,x^n*coeff h n

theorem monomial_minor {x y:ℝ} (y0:0≤y) (yx:y≤x) {n m:ℕ} (nm:n≤m) :
    0≤x^m*y^n-y^m*x^n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le nm
  have e:=pow_le_pow_left₀ y0 yx k
  have h:=mul_nonneg (mul_nonneg (pow_nonneg (y0.trans yx) n) (pow_nonneg y0 n)) (sub_nonneg.mpr e)
  simpa only [pow_add] using (show 0≤x^n*x^k*y^n-y^n*y^k*x^n by linarith only [show 0≤x^n*x^k*y^n-y^n*y^k*x^n by convert h using 1 <;> ring])

def determinant (L H y x:ℝ) (k:ℕ) := prefixSum H x k*prefixSum L y k-prefixSum H y k*prefixSum L x k

theorem determinant_step (L H y x:ℝ) (k:ℕ) :
    determinant L H y x (k+1)=determinant L H y x k+
      ∑ n ∈ range k,(coeff H k*coeff L n-coeff H n*coeff L k)*(x^k*y^n-y^k*x^n) := by
  calc
    _=determinant L H y x k+ (x^k*coeff H k*prefixSum L y k+prefixSum H x k*(y^k*coeff L k)-
      y^k*coeff H k*prefixSum L x k-prefixSum H y k*(x^k*coeff L k)) := by
      simp only [determinant,prefixSum,sum_range_succ]; ring
    _=_ := by
      congr 1
      simp only [prefixSum,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i hi; ring

theorem determinant_nonneg {L H y x:ℝ} (L0:0<L) (lh:L≤H) (y0:0≤y) (yx:y≤x) (k:ℕ) :
    0≤determinant L H y x k := by
  induction k with
  | zero => simp [determinant,prefixSum]
  | succ k ih =>
    rw [determinant_step]
    exact add_nonneg ih (sum_nonneg (fun n hn ↦ mul_nonneg
      (coeff_minor L0 lh (mem_range.mp hn).le) (monomial_minor y0 yx (mem_range.mp hn).le)))

theorem series_minor {L H y x:ℝ} (L0:0<L) (lh:L≤H) (y0:0≤y) (yx:y≤x) (x1:x<1) :
    series H y*series L x ≤ series H x*series L y := by
  have f {h t:ℝ} (hh:0<h) (t0:0≤t) (t1:t<1) :
      Tendsto (prefixSum h t) atTop (𝓝 (series h t)) := (real_sum hh t0 t1).tendsto_sum_nat
  have H0:=L0.trans_le lh; have x0:=y0.trans yx; have y1:=yx.trans_lt x1
  have g:=((f H0 x0 x1).mul (f L0 y0 y1)).sub ((f H0 y0 y1).mul (f L0 x0 x1))
  exact sub_nonneg.mp (ge_of_tendsto g (Eventually.of_forall (determinant_nonneg L0 lh y0 yx)))

#print axioms series_minor
end AdS5CFT4.SUSY.PositiveBlock
