import AdS5CFT4.Localization.WilsonGenusFirst
import AdS5CFT4.Localization.PlanarDefect
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Strong-coupling growth of the first handle
At fixed coupling we computed the actual first nonplanar coefficient.
Its full-coupling value is determined by the independently measured planar
defect response. This controls two strong-coupling orders of the ratio:
W₁/W₀=λ√λ/96−λ/64+o(λ). The rank limit precedes the coupling limit. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

private theorem planar_sum {x : ℝ} (hx : 0≤x) :
    Summable (fun n : ℕ ↦ x^n/denom n) := by
  simpa only [genus_zero,Nat.cast_one,one_mul] using term_summable x hx 0

private theorem planar_shift {x : ℝ} (hx : 0≤x) :
    besselRatio x=1+∑' n : ℕ, x^(n+1)/denom (n+1) := by
  simpa [besselRatio,denom] using ((planar_sum hx).sum_add_tsum_nat_add 1).symm

private theorem planar_pos {x : ℝ} (hx : 0≤x) : 0<besselRatio x := by
  rw [planar_shift hx]
  exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun n ↦ div_nonneg (pow_nonneg hx _) (denom_pos _).le))

def besselSlope (x : ℝ) := ∑' n : ℕ, x^n/((n.factorial:ℝ)*(n+2).factorial)

theorem bessel_hasDeriv {x : ℝ} (hx : 0<x) : HasDerivAt besselRatio (besselSlope x) x := by
  let g := fun (n : ℕ) (y : ℝ) ↦ y^(n+1)/denom (n+1)
  let dg := fun (n : ℕ) (y : ℝ) ↦ y^n/((n.factorial:ℝ)*(n+2).factorial)
  let R := x+1
  have hR : x < R := by dsimp [R];linarith
  have hs : x∈Ioo (0:ℝ) R := ⟨hx,hR⟩
  have hh := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=dg)
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    hs ((summable_nat_add_iff 1).mpr (planar_sum hx.le)) hs
  · refine (hh.const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using planar_shift hy.le
  · intro n y _
    have h := ((hasDerivAt_id' y).pow (n+1)).div_const (denom (n+1))
    apply h.congr_deriv
    simp only [Nat.add_sub_cancel,mul_one,denom,dg,Nat.factorial_succ n]
    push_cast
    field_simp
  · intro n y hy
    change ‖y^n/((n.factorial:ℝ)*(n+2).factorial)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [hy.1.le])]
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.1.le hy.2.le n) (by positivity)).trans
    apply div_le_div_of_nonneg_left (pow_nonneg (hx.le.trans hR.le) n) (by positivity)
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    exact_mod_cast Nat.factorial_pos (n+2)

theorem relative_genus_one_exact {lam : ℝ} (hl : 0<lam) :
    firstCorrection (lam/4)/besselRatio (lam/4) =
      π^2*lam/24*circleResponse (fun l ↦ besselRatio (l/4)) lam := by
  have hb := bessel_hasDeriv (show 0<lam/4 by positivity)
  have he := hb.comp lam ((hasDerivAt_id' lam).div_const 4)
  have hd := he.log (planar_pos (show 0≤lam/4 by positivity)).ne'
  change HasDerivAt (fun l ↦ log (besselRatio (l/4))) _ lam at hd
  rw [circleResponse,hd.deriv]
  simp only [Function.comp_apply]
  change (lam/4)^2/12*besselSlope (lam/4)/besselRatio (lam/4) = _
  field_simp (disch := first | positivity | exact (planar_pos (show 0≤lam/4 by positivity)).ne')
  <;> ring

theorem relative_genus_one_strong :
    Tendsto (fun lam : ℝ ↦
      (firstCorrection (lam/4)/besselRatio (lam/4) - lam*√lam/96)/lam)
        atTop (𝓝 (-1/64)) := by
  have H := planar_response_strong.const_mul (π^2/24)
  have hc : π^2/24*(-3/(8*π^2))=(-1/64:ℝ) := by field_simp;ring
  rw [hc] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hl
  rw [relative_genus_one_exact hl]
  field_simp [hl.ne'];ring

#print axioms relative_genus_one_exact
#print axioms relative_genus_one_strong
end AdS5CFT4.Localization.WilsonGenus
