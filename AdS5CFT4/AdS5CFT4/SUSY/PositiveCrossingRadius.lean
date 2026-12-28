import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Genuine Euclidean radial coordinate at z=bar z. The explicit
point pair 1/3,2/3 supplies a rational rigorous radius-ratio
bound rather than a numerical search for crossing positivity. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real

def rho(z:ℝ):ℝ:=(1-sqrt (1-z))/(1+sqrt (1-z))
def lowR:ℝ:=rho (1/3)
def highR:ℝ:=rho (2/3)
def ratio:ℝ:=lowR/highR

lemma actual_radial {z:ℝ}(h:z≤1):
    rho z=z/(1+sqrt (1-z))^2:=by
  have P:0<1+sqrt (1-z):=by positivity
  unfold rho
  field_simp [P.ne']
  nlinarith [sq_sqrt (by linarith:0≤1-z)]

lemma radial_pos {z:ℝ}(h:0<z)(h':z<1):0<rho z:=by
  rw [actual_radial h'.le]
  positivity

lemma radial_lt_one {z:ℝ}(h:z<1):rho z<1:=by
  apply (div_lt_iff₀ (by positivity:0<1+sqrt (1-z))).2
  have H:sqrt (1-z)>0:=sqrt_pos.2 (by linarith)
  linarith

lemma low_pos:0<lowR:=radial_pos (by norm_num) (by norm_num)
lemma high_pos:0<highR:=radial_pos (by norm_num) (by norm_num)
lemma high_lt_one:highR<1:=radial_lt_one (by norm_num)

lemma low_bound:lowR<23/227:=by
  have H:sqrt (2/3:ℝ)>102/125:=by
    have E:=sq_sqrt (by norm_num:0≤(2/3:ℝ))
    have P:sqrt (2/3:ℝ)≥0:=sqrt_nonneg _
    by_contra! A
    have N:((102/125:ℝ)+sqrt (2/3))*(102/125-sqrt (2/3))≥0:=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold lowR rho
  rw [show (1:ℝ)-1/3=2/3 by ring]
  apply (div_lt_iff₀ (by positivity:0<1+sqrt (2/3))).2
  linarith

lemma high_bound:211/789<highR:=by
  have H:sqrt (1/3:ℝ)<289/500:=by
    have E:=sq_sqrt (by norm_num:0≤(1/3:ℝ))
    have P:sqrt (1/3:ℝ)≥0:=sqrt_nonneg _
    by_contra! A
    have N:(sqrt (1/3)+(289/500:ℝ))*(sqrt (1/3)-289/500)≥0:=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold highR rho
  rw [show (1:ℝ)-2/3=1/3 by ring]
  apply (lt_div_iff₀ (by positivity:0<1+sqrt (1/3))).2
  linarith

theorem actual_ratio_bound:0<ratio ∧ ratio<19/50:=by
  constructor
  · exact div_pos low_pos high_pos
  · apply (div_lt_iff₀ high_pos).2
    linarith [low_bound,high_bound]

lemma low_le_high:lowR≤highR:=by
  have H:ratio<1:=(actual_ratio_bound.2).trans (by norm_num)
  exact (div_lt_one high_pos).1 H |>.le

/-- A uniform positive margin at these physical cross-ratios
for every shifted dimension β≥6. -/
theorem actual_uniform_margin {β:ℝ}(h:6≤β):
    1/80≤(1/16:ℝ)-16*ratio^β:=by
  have P:0<ratio:=actual_ratio_bound.1
  have Q:ratio≤1:=(actual_ratio_bound.2).le.trans (by norm_num)
  have E:=rpow_le_rpow_of_exponent_ge P Q h
  have T:ratio^β≤(19/50:ℝ)^6:=by
    refine E.trans ?_
    rw [show (6:ℝ)=(6:ℕ) by norm_num,rpow_natCast]
    exact pow_le_pow_left₀ P.le actual_ratio_bound.2.le _
  norm_num at T ⊢
  linarith

#print axioms actual_radial
#print axioms actual_ratio_bound
#print axioms actual_uniform_margin
end AdS5CFT4.SUSY.PositiveCrossing
