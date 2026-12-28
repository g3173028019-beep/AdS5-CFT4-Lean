import AdS5CFT4.Localization.Planar
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Actual entire signed real Bessel generating functions and
their derivatives, from genuine summable uniform bounds on
every bounded interval. -/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def shiftTerm(a k:ℕ)(u:ℝ):ℝ:=u^k/((k.factorial:ℝ)*(k+a).factorial)
def shiftBessel(a:ℕ)(u:ℝ):ℝ:=∑'k:ℕ,shiftTerm a k u

lemma shift_bound(a k:ℕ){u R:ℝ}(H:|u| ≤ R)(R0:0 ≤ R):
    ‖shiftTerm a k u‖ ≤ R^k/k.factorial:=by
  unfold shiftTerm
  rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ |u|^k/k.factorial := by
      apply div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) _) (by positivity)
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      exact_mod_cast Nat.factorial_pos (k+a)
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) H k) (by positivity)

lemma shift_summable(a:ℕ)(u:ℝ):Summable (shiftTerm a · u):=
  (Real.summable_pow_div_factorial |u|).of_norm_bounded (fun k=>shift_bound a k le_rfl (abs_nonneg _))

lemma shift_decomp(a:ℕ)(u:ℝ):
    shiftBessel a u=(1:ℝ)/a.factorial+∑'n:ℕ,shiftTerm a (n+1) u:=by
  unfold shiftBessel
  rw [←(shift_summable a u).sum_add_tsum_nat_add 1]
  simp [shiftTerm]

lemma shift_term_deriv(a k:ℕ)(u:ℝ):
    HasDerivAt (shiftTerm a (k+1)) (shiftTerm (a+1) k u) u:=by
  unfold shiftTerm
  have H:=((hasDerivAt_id' u).pow (k+1)).div_const (((k+1).factorial:ℝ)*(k+1+a).factorial)
  apply H.congr_deriv
  rw [show k+1+a=k+(a+1) by omega,Nat.factorial_succ k]
  simp only [Nat.add_sub_cancel,mul_one]
  push_cast
  field_simp <;> ring

theorem shift_hasDeriv(a:ℕ)(u:ℝ):HasDerivAt (shiftBessel a) (shiftBessel (a+1) u) u:=by
  let R:=|u|+1
  have R0:0 < R:=by unfold R;positivity
  have U:u∈Ioo (-R) R:=by
    constructor
    · dsimp [R];linarith [neg_abs_le u]
    · dsimp [R];linarith [le_abs_self u]
  have H:=hasDerivAt_tsum_of_isPreconnected (g:=fun k=>shiftTerm a (k+1))
    (g':=shiftTerm (a+1)) (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun k y _=>shift_term_deriv a k y)
    (fun k y Y=>shift_bound (a+1) k (abs_le.mpr ⟨Y.1.le,Y.2.le⟩) R0.le)
    U ((summable_nat_add_iff 1).mpr (shift_summable a u)) U
  apply (H.const_add (1/(a.factorial:ℝ))).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y=> shift_decomp a y)

lemma shift_one(u:ℝ):shiftBessel 1 u=besselRatio u:=rfl

theorem signed_bessel_deriv(u:ℝ):HasDerivAt besselRatio (shiftBessel 2 u) u:=by
  exact shift_hasDeriv 1 u

theorem continuous_signed_bessel:Continuous besselRatio:=
  continuous_iff_continuousAt.mpr fun u=> (signed_bessel_deriv u).continuousAt

#print axioms signed_bessel_deriv
end AdS5CFT4.Localization.WilsonZeros
