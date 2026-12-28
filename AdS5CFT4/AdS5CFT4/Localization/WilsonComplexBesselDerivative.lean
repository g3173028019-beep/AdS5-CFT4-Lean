import AdS5CFT4.Localization.WilsonComplexRootBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
/-! Entire complex Bessel series via genuine derivative term bounds,
and its selected nonzero derivative at the first planar boundary zero. -/
noncomputable section
open Complex Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def cShiftTerm(a k:ℕ)(z:ℂ):ℂ:=z^k/((k.factorial:ℂ)*(k+a).factorial)
def cShift(a:ℕ)(z:ℂ):ℂ:=∑'k:ℕ,cShiftTerm a k z

lemma cShift_bound(a k:ℕ){z:ℂ}{R:ℝ}(H:‖z‖≤R):‖cShiftTerm a k z‖≤R^k/k.factorial:=by
  unfold cShiftTerm
  rw [norm_div,norm_pow,norm_mul,norm_natCast,norm_natCast]
  calc
    _ ≤ ‖z‖^k/k.factorial := by
      apply div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _) (by positivity)
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      exact_mod_cast Nat.factorial_pos (k+a)
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) H k) (by positivity)

lemma cShift_summable(a:ℕ)(z:ℂ):Summable (cShiftTerm a · z):=
  (Real.summable_pow_div_factorial ‖z‖).of_norm_bounded (fun k=>cShift_bound a k le_rfl)

lemma cShift_decomp(a:ℕ)(z:ℂ):
    cShift a z=(1:ℂ)/a.factorial+∑'n:ℕ,cShiftTerm a (n+1) z:=by
  unfold cShift
  rw [←(cShift_summable a z).sum_add_tsum_nat_add 1]
  simp [cShiftTerm]

lemma cShift_term_deriv(a k:ℕ)(z:ℂ):
    HasDerivAt (cShiftTerm a (k+1)) (cShiftTerm (a+1) k z) z:=by
  unfold cShiftTerm
  have H:=((hasDerivAt_id' z).pow (k+1)).div_const (((k+1).factorial:ℂ)*(k+1+a).factorial)
  apply H.congr_deriv
  rw [show k+1+a=k+(a+1) by omega,Nat.factorial_succ k]
  simp only [Nat.add_sub_cancel,mul_one]
  push_cast
  field_simp <;> ring

theorem cShift_deriv(a:ℕ)(z:ℂ):HasDerivAt (cShift a) (cShift (a+1) z) z:=by
  let R:=‖z‖+1
  have Z:z∈Metric.ball (0:ℂ) R:=by simp [Metric.mem_ball,dist_zero_right,R]
  have H:=hasDerivAt_tsum_of_isPreconnected (g:=fun k=>cShiftTerm a (k+1))
    (g':=cShiftTerm (a+1)) (Real.summable_pow_div_factorial R) Metric.isOpen_ball Metric.isPreconnected_ball
    (fun k y _=>cShift_term_deriv a k y)
    (fun k y Y=>cShift_bound (a+1) k ((show ‖y‖<R by simpa [Metric.mem_ball,dist_zero_right] using Y).le))
    Z ((summable_nat_add_iff 1).mpr (cShift_summable a z)) Z
  apply (H.const_add (1/(a.factorial:ℂ))).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y=>cShift_decomp a y)

theorem cBessel_deriv(z:ℂ):HasDerivAt cBessel (cShift 2 z) z:=cShift_deriv 1 z

theorem cBessel_entire(z:ℂ):AnalyticAt ℂ cBessel z:=
  (show Differentiable ℂ cBessel from fun w=>(cBessel_deriv w).differentiableAt).analyticAt z

lemma cShift_real(a:ℕ)(u:ℝ):cShift a (u:ℂ)=(shiftBessel a u:ℂ):=by
  unfold cShift shiftBessel
  calc
    _=∑'k:ℕ,(shiftTerm a k u:ℂ):=by
      apply tsum_congr
      intro k
      unfold cShiftTerm shiftTerm
      push_cast <;> rfl
    _=_:=by rw [Complex.ofReal_tsum]

theorem planar_boundary_simple:deriv cBessel ((-firstRoot:ℝ):ℂ) ≠ 0:=by
  rw [(cBessel_deriv _).deriv,cShift_real]
  exact_mod_cast (slope_positive first_root_spec.1.le first_root_spec.2.1.le).ne'

def planarResponse(z:ℂ):ℂ:=z/(2*(Real.pi:ℂ)^2)*(cShift 2 z/cBessel z)

#print axioms cBessel_entire
#print axioms planar_boundary_simple
end AdS5CFT4.Localization.WilsonZeros
