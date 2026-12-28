import AdS5CFT4.Moduli.D3MagneticSpin
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic

/-! The actual supertrace times the Landau factor divided by t⁴ has a
removable zero. Bound it globally for the proper-time integral instead
of interchanging a formal local series with an unbounded integral. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Set Filter
open scoped Topology

def shc (t : ℝ) := dslope Real.sinh 0 t

theorem shc_zero : shc 0=1 := by simp [shc,dslope_same,Real.deriv_sinh]
theorem shc_value {t : ℝ} (ht : t≠0) : shc t=sinh t/t := by
  simp [shc,dslope_of_ne _ ht,slope_def_field]
theorem shc_even (t : ℝ) : shc (-t)=shc t := by
  by_cases h : t=0
  · simp [h]
  · rw [shc_value (neg_ne_zero.mpr h),shc_value h,Real.sinh_neg,neg_div_neg_eq]
theorem shc_abs (t : ℝ) : shc |t|=shc t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,shc_even]
theorem shc_cont : Continuous shc := by
  apply continuous_iff_continuousAt.mpr; intro t
  rcases eq_or_ne t 0 with rfl|ht
  · exact continuousAt_dslope_same.mpr (Real.hasDerivAt_sinh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne ht).mpr Real.continuous_sinh.continuousAt

theorem shc_bounds (t : ℝ) : 1≤shc t ∧ shc t≤exp |t| := by
  rw [←shc_abs t]
  rcases (abs_nonneg t).eq_or_lt with h|h
  · simp [←h,shc_zero]
  rw [shc_value h.ne']
  refine ⟨(le_div_iff₀ h).mpr (by simpa using Real.self_le_sinh_iff.mpr h.le),?_⟩
  apply (div_le_iff₀ h).mpr
  have e : exp (-|t|)=(exp |t|) * exp (-2*|t|) := by rw [← exp_add]; congr 1 <;> ring
  rw [Real.sinh_eq,e]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-2*|t|)) (exp_pos |t|).le]

def form (t : ℝ) := (shc (t/2))^4/shc t

theorem form_zero : form 0=1 := by simp [form,shc_zero]
theorem form_cont : Continuous form :=
  ((shc_cont.comp (continuous_id.div_const 2)).pow 4).div shc_cont
    (fun t↦ne_of_gt (lt_of_lt_of_le zero_lt_one (shc_bounds t).1))
theorem form_bounds (t : ℝ) : 0≤form t ∧ form t≤exp (2*|t|) := by
  have hi := shc_bounds t; have hh := shc_bounds (t/2)
  have p : 0<shc t := by linarith [hi.1]
  unfold form
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (shc (t/2))^4 := div_le_self (by positivity) hi.1
    _ ≤ (exp |t/2|)^4 := pow_le_pow_left₀ (by linarith [hh.1]) hh.2 _
    _ = _ := by rw [← exp_natCast_mul,abs_div]; congr 1 <;> norm_num <;> ring

theorem orbit_spin_factor (t : ℝ) :
    (t/sinh t)*spinTrace t=t^4*form t := by
  rw [finite_supertrace]
  by_cases h : t=0
  · simp [h]
  have ht : t/2≠0 := div_ne_zero h (by norm_num)
  have hs : sinh t≠0 := by simpa using h
  have ch : cosh t-1=2*sinh (t/2)^2 := by
    have e := Real.cosh_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at e
    linarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  rw [ch,form,shc_value ht,shc_value h]
  field_simp <;> ring

#print axioms orbit_spin_factor
#print axioms form_bounds
end AdS5CFT4.Moduli.Schwinger
