import AdS5CFT4.SUSY.MarginalTimeMomentKernel

/-! Actual off-diagonal transitions from an isolated
state in a regulated cylinder spectral frame. The two
source amplitudes are measured matrix elements, hence
square-summable on the closed projected packet. A
uniform nonzero gap is explicit; excited states may
have both positive and negative transition energies. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Set MeasureTheory
open scoped ComplexConjugate
variable {I:Type*}[Countable I]

structure Data(I:Type*) where
  gap:I→ℝ
  δ:ℝ
  positive:0<δ
  isolated:∀i,δ≤|gap i|
  x:I→ℂ
  y:I→ℂ
  x_ref:Summable (fun i=>‖(x i)‖^2)
  y_ref:Summable (fun i=>‖(y i)‖^2)

def cross(d:Data I)(i:I):ℂ:=conj (d.x i)*d.y i

lemma cross_bound(d:Data I)(i:I):
    ‖cross d i‖≤(‖d.x i‖^2+‖d.y i‖^2)/2:=by
  rw [cross,norm_mul,RCLike.norm_conj]
  nlinarith [sq_nonneg (‖d.x i‖-‖d.y i‖)]

lemma cross_summable(d:Data I):Summable (fun i=>‖cross d i‖):=
  ((d.x_ref.add d.y_ref).div_const 2).of_nonneg_of_le (fun _=>norm_nonneg _) (cross_bound d)

lemma gap_positive(d:Data I)(i:I): 0 < |d.gap i| := lt_of_lt_of_le d.positive (d.isolated i)

def crossMoment(d:Data I)(k:ℕ)(i:I)(t:ℝ):ℂ:=
  cross d i*(decayMoment k |d.gap i| t:ℂ)

def stableCorrelator(d:Data I)(t:ℝ):ℂ:=∑'i,crossMoment d 0 i t

lemma crossMoment_summable(d:Data I)(k:ℕ){t:ℝ}(T:0≤t):
    Summable (fun i=>‖crossMoment d k i t‖):=by
  apply ((cross_summable d).mul_right (t^k)).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [crossMoment,norm_mul,Complex.norm_real]
  unfold decayMoment
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg T _) (Real.exp_pos _).le)]
  have H:Real.exp (-((|d.gap i|)*t))≤1:=Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) T))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg T _) H) (norm_nonneg _)

lemma crossMoment_integrable(d:Data I)(k:ℕ)(i:I):
    IntegrableOn (crossMoment d k i) (Ioi (0:ℝ)):=
  decay_weighted_integrable k (gap_positive d i) (cross d i)

lemma crossMoment_integral_bound(d:Data I)(k:ℕ)(i:I):
    (∫ t in Ioi (0:ℝ),‖crossMoment d k i t‖)≤‖cross d i‖*(k.factorial/d.δ^(k+1)):=by
  unfold crossMoment
  rw [actual_decay_norm k (gap_positive d i)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity [d.positive])
      (pow_le_pow_left₀ d.positive.le (d.isolated i) _)) (norm_nonneg _)

lemma crossMoment_read(d:Data I)(k:ℕ)(t:ℝ):
    (∑'i,crossMoment d k i t)=(t^k:ℝ)*stableCorrelator d t:=by
  unfold stableCorrelator
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  simp [crossMoment,decayMoment]
  push_cast
  ring

theorem actual_stable_time_moment(d:Data I)(k:ℕ):
    (∫t in Ioi (0:ℝ),(t^k:ℝ)*stableCorrelator d t)=
      ∑'i,cross d i*((k.factorial/|d.gap i| ^(k+1):ℝ):ℂ):=by
  simp_rw [←crossMoment_read]
  rw [←integral_tsum_of_summable_integral_norm (crossMoment_integrable d k) ?_]
  · exact tsum_congr (fun i=>actual_decay_weighted k (gap_positive d i) (cross d i))
  · exact ((cross_summable d).mul_right (k.factorial/d.δ^(k+1))).of_nonneg_of_le
      (fun i=>integral_nonneg (fun _=>norm_nonneg _)) (crossMoment_integral_bound d k)

#print axioms cross_summable
#print axioms crossMoment_summable
#print axioms actual_stable_time_moment
end AdS5CFT4.SUSY.MarginalTimeMoment
