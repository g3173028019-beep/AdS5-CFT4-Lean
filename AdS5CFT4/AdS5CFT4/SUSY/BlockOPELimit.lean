import AdS5CFT4.SUSY.DolanOsborn
import Mathlib.Algebra.Ring.GeomSum

/-! # Radial OPE boundary condition selects the stated spin and dimension
At fixed, separated complex directions (x,y), scale both by positive real t.
After stripping t^Δ the literal 4d block tends to its spin-ℓ homogeneous
angular character, not an unspecified multiple of a Casimir eigenfunction.
This is a single-block limit, not convergence of a complete CFT OPE. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open Filter Finset
open scoped Topology ENNReal

def direction (h x t : ℂ) (a b : ℂ) := x^h*(gauss (h+a) (h+b) (2*h)).sum (t*x)

theorem seed_scale (a b h x : ℂ) {t : ℝ} (ht : 0≤t) :
    seed a b h ((t:ℂ)*x)=(t:ℂ)^h*direction h x t a b := by
  rw [seed,Complex.ofReal_mul_cpow ht]; unfold direction; ring

theorem radial_direction (a b h x : ℂ) (ok : Regular (2*h)) :
    Tendsto (fun t:ℝ ↦ direction h x t a b) (𝓝[>] 0) (𝓝 (x^h)) := by
  let p:=gauss (h+a) (h+b) (2*h)
  have rx : ‖(0:ℂ)‖ₑ<p.radius := by simpa only [eNorm_zero] using zero_lt_one.trans_le (gauss_radius _ _ _ ok)
  have arg : Tendsto (fun t:ℝ ↦ (t:ℂ)*x) (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x:=0)).mul_const x
  have val := ((slope_deriv p rx).continuousAt.tendsto.comp arg).const_mul (x^h)
  rw [show p.sum 0=1 from gauss_normalization ..,mul_one] at val
  exact val

theorem block_scale (a b Δ x y:ℂ) (ℓ:ℕ) {t:ℝ} (ht:0<t) :
    dolanOsborn a b Δ ℓ ((t:ℂ)*x) ((t:ℂ)*y)/(t:ℂ)^Δ =
      pref x y*(direction (high Δ ℓ) x t a b*direction (low Δ ℓ) y t a b-
        direction (low Δ ℓ) x t a b*direction (high Δ ℓ) y t a b) := by
  have nz:(t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have P : pref ((t:ℂ)*x) ((t:ℂ)*y)=(t:ℂ)*pref x y := by
    unfold pref; rw [← mul_sub]; by_cases e:x=y
    · simp [e]
    · field_simp [nz,sub_ne_zero.mpr e]
  have pw : (t:ℂ)*(t:ℂ)^(high Δ ℓ)*(t:ℂ)^(low Δ ℓ)=(t:ℂ)^Δ := by
    calc
      _=(t:ℂ)^((1:ℂ)+high Δ ℓ+low Δ ℓ) := by rw [Complex.cpow_add _ _ nz,Complex.cpow_add _ _ nz,Complex.cpow_one]
      _=_ := by congr 1; unfold high low; ring
  unfold dolanOsborn block alternating
  rw [P,seed_scale _ _ _ _ ht.le,seed_scale _ _ _ _ ht.le,
    seed_scale _ _ _ _ ht.le,seed_scale _ _ _ _ ht.le]
  apply (div_eq_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl nz))).2
  rw [← pw]; ring

def angular (ℓ:ℕ) (x y:ℂ) := ∑ i ∈ range (ℓ+1), x^i*y^(ℓ-i)

theorem leading_character (Δ:ℂ) (ℓ:ℕ) {x y:ℂ} (nx:x≠0) (ny:y≠0) (ne:x≠y) :
    pref x y*(x^(high Δ ℓ)*y^(low Δ ℓ)-x^(low Δ ℓ)*y^(high Δ ℓ)) =
      x*y*x^(low Δ ℓ)*y^(low Δ ℓ)*angular ℓ x y := by
  have gap : high Δ ℓ=low Δ ℓ+((ℓ+1:ℕ):ℂ) := by unfold high low; push_cast; ring
  have g : angular ℓ x y*(x-y)=x^(ℓ+1)-y^(ℓ+1) := by simpa [angular] using geom_sum₂_mul x y (ℓ+1)
  rw [gap,Complex.cpow_add _ _ nx,Complex.cpow_add _ _ ny,Complex.cpow_natCast,Complex.cpow_natCast]
  unfold pref
  calc
    _=x*y*x^(low Δ ℓ)*y^(low Δ ℓ)*((x^(ℓ+1)-y^(ℓ+1))/(x-y)) := by ring
    _=_ := by rw [← g,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]

theorem radial_OPE {a b Δ x y : ℂ} {ℓ:ℕ} (nx:x≠0) (ny:y≠0) (ne:x≠y)
    (highOK:Regular (2*high Δ ℓ)) (lowOK:Regular (2*low Δ ℓ)) :
    Tendsto (fun t:ℝ ↦ dolanOsborn a b Δ ℓ ((t:ℂ)*x) ((t:ℂ)*y)/(t:ℂ)^Δ) (𝓝[>] 0)
      (𝓝 (x*y*x^(low Δ ℓ)*y^(low Δ ℓ)*angular ℓ x y)) := by
  have X:=radial_direction a b _ x highOK; have V:=radial_direction a b _ y highOK
  have U:=radial_direction a b _ x lowOK; have Y:=radial_direction a b _ y lowOK
  rw [← leading_character Δ ℓ nx ny ne]
  apply (((X.mul Y).sub (U.mul V)).const_mul (pref x y)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (block_scale a b Δ x y ℓ ht).symm

#print axioms leading_character
#print axioms radial_OPE
end AdS5CFT4.SUSY.Blocks
