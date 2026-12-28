import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Actual Euclidean damped transition moment kernel.
The positive frequency is the absolute gap after
resolving the upper/lower energy spectral projection.
All integer time moments are true improper integrals. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Set MeasureTheory

def decayMoment(k:ℕ)(r t:ℝ):ℝ:=t^k*Real.exp (-(r*t))

lemma actual_decay_moment(k:ℕ){r:ℝ}(R:0<r):
    (∫t in Ioi (0:ℝ),decayMoment k r t)=k.factorial/r^(k+1):=by
  have H:=integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (by positivity) R
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial] at H
  rw [←Nat.cast_add_one] at H
  simp only [Real.rpow_natCast] at H
  unfold decayMoment
  simp_rw [one_div,inv_pow] at H
  rw [H]
  ring

lemma decay_moment_integrable(k:ℕ){r:ℝ}(R:0<r):
    IntegrableOn (decayMoment k r) (Ioi (0:ℝ)):=by
  by_contra H
  have J:=actual_decay_moment k R
  rw [integral_undef H] at J
  have K:0<(k.factorial:ℝ)/r^(k+1):=by positivity
  linarith

lemma decay_moment_nonnegative(k:ℕ)(r:ℝ){t:ℝ}(T:t∈Ioi (0:ℝ)):
    0≤decayMoment k r t:=mul_nonneg (pow_nonneg T.le _) (Real.exp_pos _).le

lemma actual_decay_weighted(k:ℕ){r:ℝ}(R:0<r)(a:ℂ):
    (∫t in Ioi (0:ℝ),a*(decayMoment k r t:ℂ))=
      a*((k.factorial/r^(k+1):ℝ):ℂ):=by
  rw [integral_const_mul]
  have H : (∫t in Ioi (0:ℝ), (decayMoment k r t:ℂ)) =
      ((∫t in Ioi (0:ℝ),decayMoment k r t):ℝ) := integral_ofReal
  rw [H,actual_decay_moment k R]

lemma decay_weighted_integrable(k:ℕ){r:ℝ}(R:0<r)(a:ℂ):
    IntegrableOn (fun t=>a*(decayMoment k r t:ℂ)) (Ioi (0:ℝ)):=
  (decay_moment_integrable k R).ofReal.const_mul _

lemma actual_decay_norm(k:ℕ){r:ℝ}(R:0<r)(a:ℂ):
    (∫t in Ioi (0:ℝ),‖a*(decayMoment k r t:ℂ)‖)=‖a‖*(k.factorial/r^(k+1)):=by
  rw [←actual_decay_moment k R,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  change ‖a*(decayMoment k r t:ℂ)‖=‖a‖*decayMoment k r t
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (decay_moment_nonnegative k r T)]

#print axioms actual_decay_moment
#print axioms actual_decay_weighted
#print axioms actual_decay_norm
end AdS5CFT4.SUSY.MarginalTimeMoment
