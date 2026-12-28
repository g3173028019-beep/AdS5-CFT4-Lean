import AdS5CFT4.Localization.CurvatureContourGamma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.PSeries
/-! The true convergent arctan phase of the Γ quotient. The
harmonic-log subtraction is inherited from the Euler Γ sequence,
not an arbitrary chosen kernel constant. -/
noncomputable section
open Real Filter Set Complex
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureGammaPhase

def p(n:ℕ):ℝ:=n+1
def term(n:ℕ)(u:ℝ):ℝ:=u/p n-arctan (u/p n)
def slope(n:ℕ)(u:ℝ):ℝ:=u^2/(p n*(p n^2+u^2))
def phase(u:ℝ):ℝ:= -eulerMascheroniConstant*u+∑'n:ℕ,term n u

lemma p_pos(n:ℕ):0<p n:=by unfold p;positivity
lemma term_deriv(n:ℕ)(u:ℝ):HasDerivAt (term n) (slope n u) u:=by
  have N:HasDerivAt (fun z:ℝ=>z/p n) (1/p n) u:=(hasDerivAt_id' u).div_const _
  apply (N.sub ((hasDerivAt_arctan _).comp u N)).congr_deriv
  unfold slope
  have P:=p_pos n
  field_simp [P.ne',show p n^2+u^2≠0 by positivity]
  ring
lemma slope_nonneg(n:ℕ)(u:ℝ):0≤slope n u:=by unfold slope;positivity [p_pos n]
lemma slope_bound(n:ℕ)(u:ℝ):‖slope n u‖≤u^2/(p n)^3:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (slope_nonneg n u)]
  unfold slope
  have P:=p_pos n
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos P _)
  calc _≤p n*(p n^2+u^2):=by nlinarith only [mul_nonneg P.le (sq_nonneg u)]
lemma p_sum:Summable (fun n:ℕ=>1/(p n)^3):=by
  simpa [p] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (show 1<3 by decide))

lemma local_slope_bound(n:ℕ)(u R:ℝ)(U:u∈Ioo (-R) R):
    ‖slope n u‖≤R^2*(1/(p n)^3):=by
  have V:|u|≤R:=abs_le.mpr ⟨U.1.le,U.2.le⟩
  have Q:u^2≤R^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) V 2
  apply (slope_bound n u).trans
  rw [show R^2*(1/(p n)^3)=R^2/(p n)^3 by ring]
  exact div_le_div_of_nonneg_right Q (by positivity [p_pos n])

lemma term_sum(u:ℝ):Summable (fun n:ℕ=>term n u):=by
  let R:ℝ:=|u|+1
  have R0:0<R:=by unfold R;positivity
  have U:u∈Ioo (-R) R:=by unfold R;constructor <;> linarith [neg_abs_le u,le_abs_self u]
  have Z:Summable (fun n:ℕ=>term n 0):=by simp [term,arctan_zero]
  exact summable_of_summable_hasDerivAt_of_isPreconnected
    (p_sum.mul_left (R^2)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _=>term_deriv n y) (fun n y Y=>local_slope_bound n y R Y)
    (show (0:ℝ)∈Ioo (-R) R from ⟨neg_lt_zero.mpr R0,R0⟩) Z U

lemma slope_sum(u:ℝ):Summable (fun n:ℕ=>slope n u):=by
  apply Summable.of_norm_bounded (p_sum.mul_left (u^2))
  intro n
  exact (slope_bound n u).trans (by ring_nf;exact le_rfl)

theorem actual_phase_deriv(u:ℝ):
    HasDerivAt phase (-eulerMascheroniConstant+∑'n:ℕ,slope n u) u:=by
  let R:ℝ:=|u|+1
  have R0:0<R:=by unfold R;positivity
  have U:u∈Ioo (-R) R:=by unfold R;constructor <;> linarith [neg_abs_le u,le_abs_self u]
  have Z:Summable (fun n:ℕ=>term n 0):=by simp [term,arctan_zero]
  have D:=hasDerivAt_tsum_of_isPreconnected
    (p_sum.mul_left (R^2)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _=>term_deriv n y) (fun n y Y=>local_slope_bound n y R Y)
    (show (0:ℝ)∈Ioo (-R) R from ⟨neg_lt_zero.mpr R0,R0⟩) Z U
  convert (((hasDerivAt_id' u).const_mul (-eulerMascheroniConstant)).add D) using 1
  · funext v
    rfl
  · simp

#print axioms actual_phase_deriv
end AdS5CFT4.Localization.CurvatureGammaPhase
