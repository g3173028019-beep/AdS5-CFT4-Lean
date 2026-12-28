import AdS5CFT4.Gauge.JanusTTChart
/-! A C¹ compact global trial (zero extension to both UVs).
Its denominator grows in the actual Janus near-critical throat;
no assumption of a pre-existing discrete eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open AdS5CFT4.Gauge.JanusTau Real Filter Set MeasureTheory
open scoped Topology Interval
def bump(v:ℝ):ℝ:= (1-4*v^2)^2
def bumpD(v:ℝ):ℝ:= -16*v*(1-4*v^2)
def trial(v:ℝ):ℝ:=if |v|<1/2 then bump v else 0
lemma bump_jet(v:ℝ):HasDerivAt bump (bumpD v) v:=by
  unfold bump bumpD
  convert (((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_pow 2 v).const_mul 4)).pow 2) using 1 <;>norm_num <;>ring
theorem trial_inner {v:ℝ}(hv:|v|<1/2):
    HasDerivAt trial (bumpD v) v:=by
  apply (bump_jet v).congr_of_eventuallyEq
  have E:ContinuousAt (fun v:ℝ=>|v|) v:=continuous_abs.continuousAt
  filter_upwards [E (Iio_mem_nhds hv)] with x hx
  exact if_pos hx
theorem trial_outer {v:ℝ}(hv:1/2 < |v|):
    HasDerivAt trial 0 v:=by
  apply (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq
  have E:ContinuousAt (fun v:ℝ=>|v|) v:=continuous_abs.continuousAt
  filter_upwards [E (Ioi_mem_nhds hv)] with x hx
  exact if_neg (not_lt.mpr hx.le)
theorem trial_edge {v:ℝ}(hv:|v|=1/2):
    HasDerivAt trial 0 v:=by
  have Q:v^2=1/4:=by
    have E:=congrArg (fun t:ℝ=>t^2) hv
    rw [sq_abs] at E;norm_num at E;exact E
  have Z:bump v=0:=by unfold bump;rw [Q];norm_num
  have D:bumpD v=0:=by unfold bumpD;rw [Q];ring
  have J:=bump_jet v
  rw [D] at J
  have V:trial v=0:=by unfold trial;rw [hv];simp
  rw [hasDerivAt_iff_tendsto_slope_zero] at J ⊢
  have N:Tendsto (fun h:ℝ=>‖h⁻¹ • (bump (v+h)-bump v)‖) (𝓝[≠] 0) (𝓝 0):=by simpa using J.norm
  refine squeeze_zero_norm (fun h=>?_) N
  by_cases H:|v+h|<1/2
  · rw [V,Z,show trial (v+h)=bump (v+h) from if_pos H]
  · rw [V,Z,show trial (v+h)=0 from if_neg H]
    simp <;>positivity
theorem trial_actual_jet {v:ℝ}:
    HasDerivAt trial (if |v|<1/2 then bumpD v else 0) v:=by
  rcases lt_trichotomy |v| (1/2:ℝ) with E|E|E
  · rw [if_pos E];exact trial_inner E
  · rw [if_neg (not_lt.mpr E.ge)];exact trial_edge E
  · rw [if_neg (not_lt.mpr E.le)];exact trial_outer E
theorem trial_supported {v:ℝ}(hv:1/2≤|v|):trial v=0:=if_neg (not_lt.mpr hv)
def energy(t:ℝ):ℝ:=∫v in (0:ℝ)..(1/2),pChart t v*(bumpD v)^2
def mass(t:ℝ):ℝ:=∫v in (0:ℝ)..(1/2),mChart t v*(bump v)^2
def rayleigh(t:ℝ):ℝ:=energy t/mass t
lemma chart_pos {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:v∈Icc (0:ℝ) (1/2)):
    0<yChart t v ∧ 0<normQ t v:=by
  have p:0<t:=by linarith
  have V:v^2≤1/4:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 hv.1]
  exact ⟨mul_pos p (by linarith),normQ_positive ht hu ⟨hv.1,hv.2.trans (by norm_num)⟩⟩
theorem p_cont {t:ℝ}(ht:1≤t)(hu:t<4/3):
    ContinuousOn (pChart t) (Icc 0 (1/2)):=by
  intro v hv
  have H:=chart_pos ht hu hv
  unfold pChart
  have Q:Continuous (normQ t):=by unfold normQ w;fun_prop
  have Y:Continuous (yChart t):=by unfold yChart;fun_prop
  exact (Q.continuousAt.sqrt.div (Y.continuousAt.const_mul (sqrt t)) (mul_ne_zero (sqrt_pos.2 (by linarith)).ne' H.1.ne')).continuousWithinAt
theorem m_cont {t:ℝ}(ht:1≤t)(hu:t<4/3):
    ContinuousOn (mChart t) (Icc 0 (1/2)):=by
  intro v hv
  have H:=chart_pos ht hu hv
  unfold mChart
  have Q:Continuous (normQ t):=by unfold normQ w;fun_prop
  have Y:Continuous (yChart t):=by unfold yChart;fun_prop
  exact (continuousAt_const.div ((Y.continuousAt.pow 2).mul Q.continuousAt.sqrt)
    (mul_ne_zero (pow_ne_zero 2 H.1.ne') (sqrt_pos.2 H.2).ne')).continuousWithinAt
theorem energy_cont {t:ℝ}(ht:1≤t)(hu:t<4/3):
    ContinuousOn (fun v=>pChart t v*(bumpD v)^2) (Icc 0 (1/2)):=
  (p_cont ht hu).mul (show Continuous (fun v=>(bumpD v)^2) by unfold bumpD;fun_prop).continuousOn
theorem mass_cont {t:ℝ}(ht:1≤t)(hu:t<4/3):
    ContinuousOn (fun v=>mChart t v*(bump v)^2) (Icc 0 (1/2)):=
  (m_cont ht hu).mul (show Continuous (fun v=>(bump v)^2) by unfold bump;fun_prop).continuousOn
theorem energy_bound {t:ℝ}(ht:1≤t)(hu:t<4/3):0≤energy t ∧ energy t≤ 128/3:=by
  have P:∀v∈Icc (0:ℝ) (1/2),0≤pChart t v ∧ pChart t v≤4/3:=by
    intro v hv
    have H:=chart_pos ht hu hv
    have V:v^2≤1/4:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 hv.1]
    have Y:3/4≤yChart t v:=by
      unfold yChart;nlinarith [mul_le_mul_of_nonneg_right ht (show 0≤1-v^2 by linarith)]
    have T:1≤sqrt t:=by simpa using sqrt_le_sqrt ht
    have Q:normQ t v≤1:=by
      unfold normQ
      have W:=w_bounds (show v∈Icc (0:ℝ) 1 from ⟨hv.1,hv.2.trans (by norm_num)⟩)
      exact sub_le_self _ (mul_nonneg (lam_bounds ht hu).1 (by have W0:=W.1;positivity))
    have B:0<sqrt t*yChart t v:=mul_pos (by linarith) H.1
    have R:3/4≤sqrt t*yChart t v:=Y.trans (by simpa using mul_le_mul_of_nonneg_right T H.1.le)
    unfold pChart
    refine ⟨div_nonneg (sqrt_nonneg _) B.le,?_⟩
    apply (div_le_iff₀ B).2
    have E:sqrt (normQ t v)≤1:=by simpa using sqrt_le_sqrt Q
    linarith
  have I:IntervalIntegrable (fun v=>pChart t v*(bumpD v)^2) volume 0 (1/2):=
    (energy_cont ht hu |>.mono (by rw [uIcc_of_le (by norm_num: (0:ℝ)≤1/2)])).intervalIntegrable
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun v hv=>mul_nonneg (P v hv).1 (sq_nonneg _))
  · have H:∀v∈Icc (0:ℝ) (1/2),pChart t v*(bumpD v)^2≤(256/3:ℝ):=by
      intro v hv
      have E:0≤1-4*v^2:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 hv.1]
      have V:0≤16*v*(1-4*v^2) ∧ 16*v*(1-4*v^2)≤8:=by
        refine ⟨mul_nonneg (mul_nonneg (by norm_num:0≤(16:ℝ)) hv.1) E,?_⟩
        have X:1-4*v^2≤1:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left X hv.1]
      have D:(bumpD v)^2≤64:=by unfold bumpD;nlinarith only [V.1,V.2,mul_le_mul_of_nonneg_right V.2 V.1]
      calc
        _≤(4/3)*(bumpD v)^2:=mul_le_mul_of_nonneg_right (P v hv).2 (sq_nonneg _)
        _≤_:=by linarith
    have B:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1/2) I (intervalIntegrable_const) H
    unfold energy
    norm_num at B
    exact B
#print axioms trial_actual_jet
#print axioms energy_bound
end AdS5CFT4.Gauge.JanusTT
