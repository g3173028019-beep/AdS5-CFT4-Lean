import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! # An actual dimension-raising integral for Euclidean AdS scalar contact diagrams
Let the extra boundary coordinate be u, orthogonal to the hyperplane of insertions.
The bulk height z>0 and u have a common radial denominator F(z²+u²).
A polar change of variables on the *half*-plane produces the Jacobian r and
a separate angular integral. Determine the latter by a Gaussian test and two
true Gamma moments; the result is valid for any radial profile, not just a
particular Witten diagram. Strict a>−1 excludes the near-boundary pole. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Lift
open MeasureTheory Set Real

def upper (a : ℝ) (F : ℝ→ℝ) (q : ℝ×ℝ) : ℝ :=
  if 0<q.1 then q.1^a * F (q.1^2+q.2^2) else 0
def angle (a θ : ℝ) : ℝ := if 0<cos θ then cos θ^a else 0
def angular (a : ℝ) := ∫ θ in Ioo (-π) π, angle a θ
def weight (a : ℝ) := sqrt π*Gamma ((a+1)/2)/Gamma ((a+2)/2)

/-- Actual polar Jacobian, including the half-plane restriction z>0. -/
theorem angular_reduction (a : ℝ) (F : ℝ→ℝ) :
    (∫ q : ℝ×ℝ, upper a F q) = (∫ r in Ioi (0:ℝ), r^(a+1)*F (r^2))*angular a := by
  rw [← integral_comp_polarCoord_symm]
  change (∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q.1 • upper a F (polarCoord.symm q))=_
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (g:=fun q : ℝ×ℝ => (q.1^(a+1)*F (q.1^2))*angle a q.2) (by
    rintro ⟨r,θ⟩ ⟨hr,_⟩
    have h : 0<r := hr
    change r*(if 0<r*cos θ then (r*cos θ)^a*F ((r*cos θ)^2+(r*sin θ)^2) else 0)=_
    by_cases hc : 0<cos θ
    · rw [if_pos (mul_pos h hc),show (r*cos θ)^2+(r*sin θ)^2=r^2 by
        linear_combination r^2*Real.sin_sq_add_cos_sq θ]
      simp only [angle,if_pos hc, Real.mul_rpow h.le hc.le,Real.rpow_add_one h.ne']
      ring
    · simp [angle,hc,not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt hc))])]
  exact setIntegral_prod_mul (fun r : ℝ => r^(a+1)*F (r^2)) (angle a) _ _

private theorem radial_gaussian {a : ℝ} (ha : -1<a) :
    (∫ r in Ioi (0:ℝ),r^a * exp (-(r^2))) = 1/2*Gamma ((a+1)/2) := by
  simpa only [Real.rpow_two] using integral_rpow_mul_exp_neg_rpow (by norm_num : (0:ℝ)<2) ha

private theorem cartesian_gaussian {a : ℝ} (ha : -1<a) :
    (∫ q : ℝ×ℝ, upper a (fun r=>exp (-r)) q)=1/2*Gamma ((a+1)/2)*sqrt π := by
  have h : upper a (fun r=>exp (-r)) =
    fun q : ℝ×ℝ => ((Ioi (0:ℝ)).indicator (fun z=>z^a*exp (-(z^2))) q.1)*exp (-(q.2^2)) := by
    funext q
    by_cases hz : 0<q.1 <;> simp [upper,hz,Set.indicator,neg_add_rev,Real.exp_add,mul_assoc,mul_comm,mul_left_comm]
  rw [h]
  change (∫ q : ℝ×ℝ, (Ioi (0:ℝ)).indicator (fun z => z^a*exp (-(z^2))) q.1 *
    exp (-(q.2^2)) ∂(volume.prod volume))=_
  rw [integral_prod_mul ((Ioi (0:ℝ)).indicator (fun z : ℝ => z^a*exp (-(z^2))))
      (fun u:ℝ => exp (-(u^2))),integral_indicator measurableSet_Ioi,radial_gaussian ha]
  have g := integral_gaussian (1:ℝ)
  simpa using congrArg (fun x=>1/2*Gamma ((a+1)/2)*x) g

theorem angular_value {a : ℝ} (ha : -1<a) : angular a = weight a := by
  have h := angular_reduction a (fun r=>exp (-r))
  rw [cartesian_gaussian ha,radial_gaussian (by linarith : -1<a+1),
    show a+1+1=a+2 by ring] at h
  have hg := Gamma_pos_of_pos (show 0<(a+2)/2 by linarith)
  rw [weight,eq_div_iff hg.ne']
  linarith

theorem dimension_lift {a : ℝ} (ha : -1<a) (F : ℝ→ℝ) :
    (∫ q : ℝ×ℝ,upper a F q)=weight a*(∫ r in Ioi (0:ℝ),r^(a+1)*F (r^2)) := by
  rw [angular_reduction,angular_value ha,mul_comm]

theorem weight_pos {a : ℝ} (ha : -1<a) : 0<weight a :=
  div_pos (mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by linarith)))
    (Gamma_pos_of_pos (by linarith))

/-- Bochner integrals of non-integrable functions are defined to vanish, so
a nonzero lower-dimensional integral *also certifies* upper-plane integrability. -/
theorem integrable_lift {a : ℝ} (ha : -1<a) (F : ℝ→ℝ)
    (hne : (∫ r in Ioi (0:ℝ), r^(a+1)*F (r^2)) ≠ 0) : Integrable (upper a F) :=
  Integrable.of_integral_ne_zero ((dimension_lift ha F) ▸ mul_ne_zero (weight_pos ha).ne' hne)

end AdS5CFT4.Protected.Witten.Lift
#print axioms AdS5CFT4.Protected.Witten.Lift.dimension_lift
#print axioms AdS5CFT4.Protected.Witten.Lift.integrable_lift
