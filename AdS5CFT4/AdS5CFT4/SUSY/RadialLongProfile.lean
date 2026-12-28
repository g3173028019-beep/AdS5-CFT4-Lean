import AdS5CFT4.SUSY.DiagonalLongPositivity
import AdS5CFT4.SUSY.GaussMomentOrder

/-! # The actual diagonal long-block profile is monotone after r^Δ is stripped
The Wronskian reduces to a positive product plus the ordered first Euler
moment. Its finite-prefix minors give monotonicity throughout the Euclidean
unit interval without assuming reflection positivity of a crossed difference. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222 Filter Finset
open scoped Topology ENNReal

theorem seed_derivative_real {h r:ℝ} (hh:0<h) (r0:0<r) (r1:r<1) :
    ((r^h*(h*series h r+moment h r)/r:ℝ):ℂ)=deriv (seed 0 0 h) (r:ℂ) := by
  have X:=real_patch r0 r1; have nz:(r:ℂ)≠0 := by exact_mod_cast r0.ne'
  have A:=(cpow_jet (h:ℂ) X.2).first
  have B:=slope_deriv (gauss h h (2*h)) (X.1.trans_le (gauss_radius _ _ _ (regular hh)))
  have E:= (A.mul B).deriv
  change _=deriv (fun x:ℂ ↦ x^(h:ℂ)*(gauss (h+0) (h+0) (2*h)).sum x) (r:ℂ)
  simp only [add_zero]
  change _=deriv ((fun z:ℂ ↦ z^(h:ℂ))*(gauss h h (2*h)).sum) (r:ℂ)
  rw [E,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_cpow r0.le,complex_series hh r0.le r1,moment_eq_euler hh r0.le r1]
  field_simp [nz]

def profile (d:ℝ) (ℓ:ℕ) (r:ℝ) :=
  (ℓ+1:ℕ)*series (upper d ℓ) r*series (lower d ℓ) r+jetMinor (lower d ℓ) (upper d ℓ) r

theorem profile_mono {d r s:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0≤r) (rs:r ≤ s) (s1:s < 1) :
    profile d ℓ r≤profile d ℓ s := by
  obtain ⟨l,gap⟩:=ordered_weights bound
  have lh:lower d ℓ≤upper d ℓ := by rw [gap]; exact le_add_of_nonneg_right (by positivity)
  have h:=l.trans_le lh
  unfold profile
  refine add_le_add ?_ (jetMinor_mono l lh r0 rs s1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (series_mono h r0 rs s1) (by positivity))
    (series_mono l r0 rs s1) (zero_le_one.trans (one_le_series l r0 (rs.trans_lt s1)))
    (mul_nonneg (by positivity) (zero_le_one.trans (one_le_series h (r0.trans rs) s1)))

theorem regular_profile {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0<r) (r1:r<1) :
    regularAtomic d ℓ r r=((r^d*profile d ℓ r:ℝ):ℂ) := by
  obtain ⟨l,gap⟩:=ordered_weights bound
  have h:0<upper d ℓ := by rw [gap]; positivity
  have he: upper d ℓ+lower d ℓ=d+3 := by unfold upper lower;ring
  have pr : r^(upper d ℓ)*r^(lower d ℓ)=r^d*r^3 := by
    rw [← Real.rpow_add r0,he,Real.rpow_add r0]; norm_num
  rw [regularAtomic,diagonal_value,← (real_weights d ℓ).1,← (real_weights d ℓ).2,
    ← real_seed h r0.le r1,← real_seed l r0.le r1,← seed_derivative_real h r0 r1,← seed_derivative_real l r0 r1]
  norm_cast
  unfold profile jetMinor; field_simp [r0.ne']
  set U:=upper d ℓ; set V:=lower d ℓ
  set F:=series U r; set G:=series V r; set M:=moment U r; set N:=moment V r
  change U=V+((ℓ+1:ℕ):ℝ) at gap
  calc
    _=(r^U*r^V)*(((U-V)*F*G)+(M*G-F*N)) := by ring
    _=_ := by rw [pr,show U-V=((ℓ+1:ℕ):ℝ) by linarith [gap]];ring

/-- For 0<r≤s<1 there is a quantitative suppression by the actual
superprimary dimension. A high-dimension tail estimate uses precisely this
individual block comparison, not just the leading small-r asymptotic. -/
theorem radial_ratio {d r s:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0<r) (rs:r ≤ s) (s1:s < 1) :
    (regularAtomic d ℓ r r).re≤(r/s)^d*(regularAtomic d ℓ s s).re := by
  have s0:=r0.trans_le rs; have r1:=rs.trans_lt s1
  rw [regular_profile bound r0 r1,regular_profile bound s0 s1,Complex.ofReal_re,Complex.ofReal_re]
  rw [Real.div_rpow r0.le s0.le]
  calc
    _≤r^d*profile d ℓ s := mul_le_mul_of_nonneg_left (profile_mono bound r0.le rs s1) (Real.rpow_nonneg r0.le _)
    _=_ := by field_simp [(Real.rpow_pos_of_pos s0 d).ne']

#print axioms regular_profile
#print axioms radial_ratio
end AdS5CFT4.SUSY.PositiveBlock
