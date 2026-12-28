import AdS5CFT4.Moduli.SphereSingleton
import Mathlib.Analysis.SpecificLimits.Normed

/-! Positive thermal traces of the free *on-shell* singleton shells.
y=exp(−β/(2L)); the scalar, Weyl and Maxwell seed dimensions are
1, 3/2 and 2, and each translation raises energy by 1/L. Six real
scalars, four Weyl fermions (both particle helicities), one gauge boson.
These are single-color thermal letters, not a graded index. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open Filter Module
open scoped Topology BigOperators

def bosonShell (y : ℝ) (n : ℕ) :=
  (6*(finrank ℂ (descend 0 0 n):ℝ)*y^2+
   ((finrank ℂ (descend 2 0 n)+finrank ℂ (descend 0 2 n):ℕ):ℝ)*y^4)*(y^2)^n
def fermionShell (y : ℝ) (n : ℕ) :=
  (4*((finrank ℂ (descend 1 0 n)+finrank ℂ (descend 0 1 n):ℕ):ℝ)*y^3)*(y^2)^n
def ZB (y : ℝ) := ∑' n,bosonShell y n
def ZF (y : ℝ) := ∑' n,fermionShell y n

private theorem quadratic_trace (A B C r : ℝ) (hr : ‖r‖<1) :
    HasSum (fun n : ℕ ↦ (A*(n:ℝ)^2+B*n+C)*r^n)
      (A*(r*(1+r)/(1-r)^3)+B*(r/(1-r)^2)+C*(1-r)⁻¹) := by
  have h := (((hasSum_sq_mul_geometric_of_norm_lt_one hr).mul_left A).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left B)).add
    ((hasSum_geometric_of_norm_lt_one hr).mul_left C)
  convert h using 1
  funext n; ring

theorem true_single_particle {y : ℝ} (hy : 0≤y) (h1 : y<1) :
    HasSum (bosonShell y) ((6*y^2+12*y^4-2*y^6)/(1-y^2)^3) ∧
    HasSum (fermionShell y) (16*y^3/(1-y^2)^3) := by
  have hq : y^2<1 := pow_lt_one₀ hy h1 (by decide)
  have hr : ‖y^2‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using hq
  have hn := (sub_pos.mpr hq).ne'
  have b := quadratic_trace (6*y^2+2*y^4) (12*y^2+8*y^4) (6*y^2+6*y^4) (y^2) hr
  have f := quadratic_trace (8*y^3) (24*y^3) (16*y^3) (y^2) hr
  constructor
  · convert b using 1
    · funext n
      rw [bosonShell,(free_shells n).1,(free_shells n).2.2]; push_cast; ring
    · field_simp [hn]; ring
  · convert f using 1
    · funext n
      rw [fermionShell,(free_shells n).2.1]; push_cast; ring
    · field_simp [hn]; ring

def yH := 2-Real.sqrt 3

theorem yH_range : 0<yH ∧ yH<1 := by
  have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have p := Real.sqrt_nonneg 3
  unfold yH
  constructor <;> nlinarith

theorem hagedorn_factor {y : ℝ} (hy : 0≤y) (h1 : y<1) :
    1-ZB y-ZF y = (1+y)^4*(2+Real.sqrt 3-y)*(yH-y)/(1-y^2)^3 := by
  rw [ZB,ZF,(true_single_particle hy h1).1.tsum_eq,(true_single_particle hy h1).2.tsum_eq]
  unfold yH
  have hq : y^2<1 := pow_lt_one₀ hy h1 (by decide)
  have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  field_simp [(sub_pos.mpr hq).ne']
  ring_nf
  rw [h]
  ring

theorem hagedorn_sign {y : ℝ} (hy : 0≤y) (h1 : y<1) :
    (0<1-ZB y-ZF y ↔ y<yH) ∧ (1-ZB y-ZF y=0 ↔ y=yH) ∧
    (1-ZB y-ZF y<0 ↔ yH<y) := by
  have hq : y^2<1 := pow_lt_one₀ hy h1 (by decide)
  have hp : 0<(1+y)^4*(2+Real.sqrt 3-y)/(1-y^2)^3 := by
    have := sub_pos.mpr hq
    have h : 0<2+Real.sqrt 3-y := by linarith [Real.sqrt_nonneg 3]
    positivity
  have e : 1-ZB y-ZF y=((1+y)^4*(2+Real.sqrt 3-y)/(1-y^2)^3)*(yH-y) := by
    rw [hagedorn_factor hy h1]; ring
  rw [e]
  refine ⟨(mul_pos_iff_of_pos_left hp).trans sub_pos,?_,?_⟩
  · rw [mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm]
  · constructor
    · intro h; by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hp.le (sub_nonneg.mpr hn))) h
    · exact fun h ↦ mul_neg_of_pos_of_neg hp (sub_neg.mpr h)

#print axioms true_single_particle
#print axioms hagedorn_sign
end AdS5CFT4.Moduli.Letters
