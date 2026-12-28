import AdS5CFT4.SUSY.PositivePartialWaves
import AdS5CFT4.SUSY.RegularLong2222

/-! # Quantitative lower bound on the true Euclidean diagonal
Approach the removable diagonal from separated positive real cross-ratios.
This gives (ℓ+1)r^Δ, with the actual spin, superprimary dimension and BRR
angular convention, rather than merely a nonnegative diagonal limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222 Filter Finset
open scoped Topology ENNReal

def upper (d:ℝ) (ℓ:ℕ) : ℝ := (d+4+ℓ)/2
def lower (d:ℝ) (ℓ:ℕ) : ℝ := (d+4-ℓ-2)/2

theorem real_weights (d:ℝ) (ℓ:ℕ) :
    ((upper d ℓ:ℝ):ℂ)=high ((d:ℂ)+4) ℓ ∧ ((lower d ℓ:ℝ):ℂ)=low ((d:ℂ)+4) ℓ := by
  unfold upper lower high low;push_cast;constructor <;> ring

theorem ordered_weights {d:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) :
    0<lower d ℓ ∧ upper d ℓ=lower d ℓ+(ℓ+1:ℕ) := by
  unfold upper lower;push_cast;exact ⟨by linarith,by ring⟩

theorem regular_of_ordered {d x y:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (y0:0<y) (yx:y<x) (x1:x<1) :
    ((realWave (upper d ℓ) (lower d ℓ) x y/(x*y)^2:ℝ):ℂ)=regularAtomic d ℓ x y := by
  obtain ⟨l,gap⟩:=ordered_weights bound
  have h:0<upper d ℓ := by rw [gap]; positivity
  have c: (x:ℂ)≠y := by exact_mod_cast yx.ne'
  rw [regular_off _ _ c,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    complex_wave h l (y0.trans yx).le y0.le x1 (yx.trans x1),(real_weights d ℓ).1,(real_weights d ℓ).2]
  rfl

theorem spin_diagonal (k:ℕ) (r:ℝ) : spinPoly k r r=(k+1:ℕ)*r^k := by
  unfold spinPoly
  calc
    _=∑ _i ∈ range (k+1),r^k := by
      apply sum_congr rfl;intro i hi
      rw [← pow_add, Nat.add_sub_of_le (by simpa using mem_range.mp hi : i≤k)]
    _=_ := by simp

theorem floor_diagonal (d:ℝ) (ℓ:ℕ) {r:ℝ} (r0:0<r) :
    floorWave ℓ (lower d ℓ) r r/(r*r)^2=(ℓ+1:ℕ)*r^d := by
  have w:lower d ℓ+lower d ℓ+(ℓ:ℝ)=d+2 := by unfold lower;ring
  have p : r^(lower d ℓ)*r^(lower d ℓ)*r^ℓ=r^d*r^2 := by
    rw [← Real.rpow_add r0,← Real.rpow_natCast r ℓ,← Real.rpow_add r0,w,Real.rpow_add r0]; norm_num
  unfold floorWave; rw [spin_diagonal,div_eq_iff (pow_ne_zero _ (mul_ne_zero r0.ne' r0.ne'))]
  linear_combination (r*r*((ℓ+1:ℕ):ℝ))*p

theorem real_patch {r:ℝ} (r0:0<r) (r1:r<1) : InPatch (r:ℂ) := by
  have h:‖(r:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0] using r1
  exact ⟨ENNReal.coe_lt_coe.mpr (show ‖(r:ℂ)‖₊<1 from h),Complex.ofReal_mem_slitPlane.mpr r0⟩

theorem diagonal_lower_bound {d r:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) (r0:0<r) (r1:r<1) :
    (ℓ+1:ℕ)*r^d ≤ (regularAtomic d ℓ r r).re ∧ (regularAtomic d ℓ r r).im=0 := by
  obtain ⟨L0,gap⟩:=ordered_weights bound
  have non:(r:ℂ)≠0 := by exact_mod_cast r0.ne'
  have T:=((regular_holo bound (real_patch r0 r1) non).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x:=r))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi r))
  have F:ContinuousAt (fun x:ℝ↦floorWave ℓ (lower d ℓ) x r/(x*r)^2) r := by
    unfold floorWave spinPoly
    fun_prop (disch:=first | positivity | exact r0.ne')
  have Q : ∀ᶠ x:ℝ in 𝓝[>] r, r<x ∧ x<1 := by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi r) (a:=r),
      (eventually_lt_nhds r1).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi r))] with x a b using ⟨a,b⟩
  constructor
  · rw [← floor_diagonal d ℓ r0]
    apply le_of_tendsto_of_tendsto (F.tendsto.mono_left nhdsWithin_le_nhds) (Complex.continuous_re.continuousAt.tendsto.comp T)
    filter_upwards [Q] with x hx
    change floorWave ℓ (lower d ℓ) x r/(x*r)^2≤(regularAtomic d ℓ x r).re
    rw [← regular_of_ordered bound r0 hx.1 hx.2,Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (floor_le_realWave L0 gap r0 hx.1 hx.2) (sq_nonneg _)
  · apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp T)
    apply tendsto_const_nhds.congr'
    filter_upwards [Q] with x hx
    change 0=(regularAtomic d ℓ x r).im
    rw [← regular_of_ordered bound r0 hx.1 hx.2];rfl

#print axioms diagonal_lower_bound
end AdS5CFT4.SUSY.PositiveBlock
