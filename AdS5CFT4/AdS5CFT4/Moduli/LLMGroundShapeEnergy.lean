import AdS5CFT4.Moduli.LLMDiskRearrangementEquality
import AdS5CFT4.Moduli.LLMSuperstarCharges
import AdS5CFT4.Moduli.LLMFermionDroplet
/-! Actual sharp black phase-plane occupation of fixed D3 charge.
Among all measurable domains with finite oscillator second moment
(not merely radial integer cells), the centered disk uniquely
minimizes the classical energy modulo a null set. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.GroundShape
open Real Metric Set MeasureTheory Filter
open scoped BigOperators

def moment(D:Set ℂ):ℝ:=∫p in D,‖p‖^2
def contrast(D:Set ℂ)(R:ℝ):ℂ→ℝ:=D.indicator (fun p=>‖p‖^2-R^2)

theorem disk_second_integrable(R:ℝ):IntegrableOn (fun p:ℂ=>‖p‖^2) (ball 0 R):=
  ((show Continuous (fun p:ℂ=>‖p‖^2) by fun_prop).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

theorem contrast_int {D:Set ℂ}(dm:MeasurableSet D)(df:volume D≠⊤)
    (m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)(R:ℝ):Integrable (contrast D R):=by
  rw [contrast,integrable_indicator_iff dm]
  exact m.sub (integrableOn_const df)

theorem contrast_value {D:Set ℂ}(dm:MeasurableSet D)(df:volume D≠⊤)
    (m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)(R:ℝ):
    (∫p,contrast D R p)=moment D-R^2*(volume D).toReal:=by
  rw [contrast,integral_indicator dm,integral_sub m (integrableOn_const df (C:=R^2)),setIntegral_const]
  unfold moment;rw [smul_eq_mul,Measure.real,mul_comm (volume D).toReal]

theorem inner_neg {R:ℝ}{p:ℂ}(h:p∈ball (0:ℂ) R):‖p‖^2-R^2<0:=by
  have P:‖p‖<R:=by simpa [mem_ball,dist_zero_right] using h
  apply sub_neg.mpr
  exact pow_lt_pow_left₀ P (norm_nonneg _) (by decide)

theorem outer_nonneg {R:ℝ}{p:ℂ}(hr:0≤R)(h:p∉ball (0:ℂ) R):0≤‖p‖^2-R^2:=by
  have P:R≤‖p‖:=by simpa [mem_ball,dist_zero_right] using h
  exact sub_nonneg.mpr (pow_le_pow_left₀ hr P _)

theorem contrast_dominated(D:Set ℂ)(p:ℂ){R:ℝ}(hr:0≤R):contrast (ball 0 R) R p≤contrast D R p:=by
  by_cases h:p∈D <;> by_cases e:p∈ball (0:ℂ) R
  · simp [contrast,h,e]
  · simp only [contrast,indicator_of_mem h,indicator_of_notMem e];exact outer_nonneg hr e
  · simp only [contrast,indicator_of_notMem h,indicator_of_mem e];exact (inner_neg e).le
  · simp [contrast,h,e]

theorem moment_minimum {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {R:ℝ}(hr:0≤R)(area:volume D=volume (ball (0:ℂ) R)):moment (ball 0 R)≤moment D:=by
  have df:volume D≠⊤:=by rw [area];exact measure_ball_lt_top.ne
  have H:=integral_mono (contrast_int measurableSet_ball measure_ball_lt_top.ne (disk_second_integrable R) R)
    (contrast_int dm df m R) (fun p=>contrast_dominated D p hr)
  rw [contrast_value measurableSet_ball measure_ball_lt_top.ne (disk_second_integrable R) R,
    contrast_value dm df m R,area] at H
  linarith

theorem strict_moment_equality {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {R:ℝ}(hr:0≤R)(area:volume D=volume (ball (0:ℂ) R)):
    moment D=moment (ball 0 R) ↔ ∀ᵐ p:ℂ ∂volume,(p∈D ↔ p∈ball 0 R):=by
  have df:volume D≠⊤:=by rw [area];exact measure_ball_lt_top.ne
  have E:moment D=moment (ball 0 R) ↔ (∫p,contrast (ball 0 R) R p)=∫p,contrast D R p:=by
    rw [contrast_value measurableSet_ball measure_ball_lt_top.ne (disk_second_integrable R) R,
      contrast_value dm df m R,area]
    constructor <;>intro h <;>linarith
  rw [E,integral_eq_iff_of_ae_le (contrast_int measurableSet_ball measure_ball_lt_top.ne (disk_second_integrable R) R)
    (contrast_int dm df m R) (.of_forall fun p=>contrast_dominated D p hr)]
  have G(p:ℂ)(off:‖p‖≠R):contrast (ball 0 R) R p=contrast D R p ↔
      (p∈D ↔ p∈ball 0 R):=by
    by_cases h:p∈D <;> by_cases e:p∈ball (0:ℂ) R
    · simp [contrast,h,e]
    · have l:R<‖p‖:=lt_of_le_of_ne (by simpa [mem_ball,dist_zero_right] using e) off.symm
      have T:0≠‖p‖^2-R^2:=ne_of_lt (sub_pos.mpr (pow_lt_pow_left₀ l hr (by decide)))
      simp [contrast,h,e,T]
    · have T:‖p‖^2-R^2≠0:=(inner_neg e).ne
      simp [contrast,h,e,T]
    · simp [contrast,h,e]
  have S:∀ᵐ p:ℂ ∂volume,‖p‖≠R:=by simpa [dist_zero_right] using Rearrangement.off_sphere_ae (0:ℂ) R
  constructor <;>intro H
  · filter_upwards [S,H] with p off eq;exact (G p off).mp eq
  · filter_upwards [S,H] with p off eq;exact (G p off).mpr eq

def excitation(D:Set ℂ)(δ:ℝ)(N:ℕ):ℝ:=moment D/(4*π*δ^2)-(N:ℝ)^2/2

theorem ground_excitation(D:Set ℂ)(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {δ:ℝ}(hd:0<δ)(N:ℕ)(area:volume D=volume (ball (0:ℂ) (edge δ N))):
    0≤excitation D δ N ∧ (excitation D δ N=0↔∀ᵐ p:ℂ ∂volume,(p∈D ↔ p∈ball 0 (edge δ N))):=by
  have hr:0≤edge δ N:=sqrt_nonneg _
  have B:moment (ball 0 (edge δ N))=2*π*δ^2*(N:ℝ)^2:=by
    rw [moment,Superstar.actual_disk_moment _ hr,show (edge δ N)^4=((edge δ N)^2)^2 by ring,edge_sq hd]
    ring
  have den:0<4*π*δ^2:=by positivity
  have C:(N:ℝ)^2/2=(2*π*δ^2*(N:ℝ)^2)/(4*π*δ^2):=by field_simp [hd.ne',pi_ne_zero];ring
  have H:=moment_minimum dm m hr area
  rw [B] at H
  unfold excitation
  constructor
  · rw [C];exact sub_nonneg.mpr (div_le_div_of_nonneg_right H den.le)
  · rw [←strict_moment_equality dm m hr area,B,C,sub_eq_zero,div_left_inj₀ den.ne']

#print axioms moment_minimum
#print axioms strict_moment_equality
#print axioms ground_excitation
end AdS5CFT4.Moduli.LLM.GroundShape
