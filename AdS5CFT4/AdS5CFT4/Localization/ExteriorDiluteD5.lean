import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LHopital
/-! Selected classical wrapped D5 dilute-latitude endpoint in the
same physical charge and tension normalization. The shrinking
S⁴ need not define a controlled quantum D5 saddle; this is
only the actual classical coefficient per unit F1 charge. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute

/-- The original previously verified D5Latitude.fraction expression.
Retain it literally rather than restoring the historical 18-leaf closure. -/
def d5Fraction(θ:ℝ):ℝ:=(θ-sin θ*cos θ)/π
def perString(θ:ℝ):ℝ:=(2/(3*π)*(sin θ)^3)/d5Fraction θ

theorem perString_exact(θ:ℝ):perString θ=(2/3*(sin θ)^3)/(θ-sin θ*cos θ):=by
  unfold perString d5Fraction
  rw [div_div_eq_mul_div]
  field_simp [pi_ne_zero] <;> ring

theorem classical_dilute_limit:Tendsto perString (𝓝[>] (0:ℝ)) (𝓝 1):=by
  change Tendsto (fun θ:ℝ=>perString θ) (𝓝[>] (0:ℝ)) (𝓝 1)
  simp_rw [perString_exact]
  have F(x:ℝ):HasDerivAt (fun y:ℝ=>2/3*(sin y)^3) (2*(sin x)^2*cos x) x:=by
    apply (((hasDerivAt_sin x).pow 3).const_mul (2/3:ℝ)).congr_deriv
    ring
  have G(x:ℝ):HasDerivAt (fun y:ℝ=>y-sin y*cos y) (2*(sin x)^2) x:=by
    apply ((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).congr_deriv
    nlinarith [sin_sq_add_cos_sq x]
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun x=>2*(sin x)^2*cos x) (g':=fun x=>2*(sin x)^2)
  · exact Eventually.of_forall F
  · exact Eventually.of_forall G
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with x X
    positivity [sin_pos_of_pos_of_lt_pi X.1 X.2]
  · simpa using (F 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · simpa using (G 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have H:=continuous_cos.continuousAt (x:=(0:ℝ))
    have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simp only [cos_zero] at T
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with x X
    have S:sin x≠0:=(sin_pos_of_pos_of_lt_pi X.1 X.2).ne'
    field_simp [S]

#print axioms classical_dilute_limit
end AdS5CFT4.Localization.ExteriorDilute
