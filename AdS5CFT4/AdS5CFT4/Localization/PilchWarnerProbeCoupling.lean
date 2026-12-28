import AdS5CFT4.Localization.PilchWarnerResolvent
import AdS5CFT4.Localization.PilchWarnerPrepotential
/-! # Exterior PW probe coupling with controlled finite mass
Scale to t=u/μ>1, h=M²/μ²=4π²/λ. The actual one-loop logarithmic
observable, normalized by 4πN/λ, is 1+E[-log(1−h/(t−y/2)²)]/(2h).
Here the expectation uses the selected Wigner density, NOT an
assertion of the exact finite-coupling massive eigenvalue density.
Prove an explicit error bound away from the cut and its genuine
small-h limit to the independent sugra axiodilaton shape t/√(t²−1).
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerProbeCoupling
open PilchWarnerResolvent PilchWarnerPrepotential

def q(t h y:ℝ):ℝ:=h/(t-y/2)^2
def qclip(t h y:ℝ):ℝ:=h*clipped t 1 y
def logProbe(t h:ℝ):ℝ:=1+semicircle (fun y ↦ -log (1-q t h y))/(2*h)
def gravityShape(t:ℝ):ℝ:=t/sqrt (t^2-1)
def error(t h y:ℝ):ℝ:= -log (1-qclip t h y)-qclip t h y

theorem q_bound {t h y:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    0≤qclip t h y ∧qclip t h y≤h/(t-1)^2 ∧qclip t h y≤1/2:=by
  have D:0<t-1:=by linarith
  have E:0<max (t-1) (t-(1:ℝ)*y/2):=D.trans_le (le_max_left _ _)
  have J:(t-1)^2≤(max (t-1) (t-(1:ℝ)*y/2))^2:=pow_le_pow_left₀ D.le (le_max_left _ _) 2
  have K:qclip t h y≤h/(t-1)^2:=by
    unfold qclip clipped
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left H.le (sq_pos_of_pos D) J
  refine ⟨?_,K,K.trans ?_⟩
  · unfold qclip clipped;positivity
  · apply (div_le_iff₀ (sq_pos_of_pos D)).2
    linarith

theorem original_q {t h y:ℝ}(T:1<t)(Y:y∈Icc (-2:ℝ) 2):
    qclip t h y=q t h y:=by
  have E:t-1≤t-y/2:=by linarith [Y.2]
  unfold qclip clipped q
  rw [one_mul,max_eq_right E,mul_one_div]

theorem error_bound {t h y:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    0≤error t h y ∧error t h y≤2*h^2/(t-1)^4:=by
  obtain ⟨R,S,U⟩:=q_bound (y:=y) T H Hh
  have V:qclip t h y<1:=by linarith
  have K:=log_pair_bounds R V
  constructor
  · unfold error;linarith [K.1]
  · unfold error
    apply K.2.trans
    have E:0<1-qclip t h y:=by linarith
    have F:0<(t-1)^2:=sq_pos_of_pos (by linarith)
    calc qclip t h y^2/(1-qclip t h y)≤2*qclip t h y^2:=by
          apply (div_le_iff₀ E).2
          nlinarith only [mul_nonneg (sq_nonneg (qclip t h y)) (show 0≤1-2*qclip t h y by linarith)]
      _≤2*(h/(t-1)^2)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R S 2) (by norm_num)
      _=2*h^2/(t-1)^4:=by rw [div_pow,←pow_mul];ring

theorem continuous_q {t h:ℝ}(T:1<t):Continuous (qclip t h):=
  (continuous_clipped T).const_mul h

theorem continuous_log {t h:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    Continuous (fun y ↦ -log (1-qclip t h y)):=by
  apply Continuous.neg
  apply Continuous.log (continuous_const.sub (continuous_q T))
  intro y
  have K:=(q_bound (y:=y) T H Hh).2.2
  change 1-qclip t h y≠0
  linarith

theorem semicircle_congr_support {f g:ℝ→ℝ}(E:EqOn f g (Icc (-2:ℝ) 2)):
    semicircle f=semicircle g:=by
  unfold semicircle
  congr 1
  apply intervalIntegral.integral_congr
  intro y Y
  have T:y∈Icc (-2:ℝ) 2:=by simpa [uIcc_of_le (by norm_num:(-2:ℝ)≤2)] using Y
  change sqrt (4-y^2)*f y=sqrt (4-y^2)*g y
  rw [E T]

theorem integral_error {t h:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    0≤semicircle (error t h) ∧semicircle (error t h)≤2*h^2/(t-1)^4:=by
  have C:Continuous (error t h):=(continuous_log T H Hh).sub (continuous_q T)
  have D:Continuous (fun y:ℝ ↦sqrt (4-y^2)):=by fun_prop
  let b:=2*h^2/(t-1)^4
  have J:IntervalIntegrable (fun y ↦sqrt (4-y^2)*error t h y) volume (-2) 2:=(D.mul C).intervalIntegrable _ _
  have K:IntervalIntegrable (fun y ↦sqrt (4-y^2)*b) volume (-2) 2:=(D.mul continuous_const).intervalIntegrable _ _
  have L:=(intervalIntegral.integral_mono_on (by norm_num:(-2:ℝ)≤2)
    J K (fun y _ ↦mul_le_mul_of_nonneg_left (error_bound T H Hh (y:=y)).2 (sqrt_nonneg _)))
  have U: (1/(2*π))*(∫y in (-2:ℝ)..2,sqrt (4-y^2)*b)=b:=by
    simp_rw [mul_comm _ b];rw [intervalIntegral.integral_const_mul]
    have A:=semicircle_mass
    unfold semicircle at A
    simp only [mul_one] at A
    calc (1/(2*π))*(b*(∫y in (-2:ℝ)..2,sqrt (4-y^2)))=
      b*((1/(2*π))*(∫y in (-2:ℝ)..2,sqrt (4-y^2))) :=by ring
      _=b:=by rw [A,mul_one]
  constructor
  · unfold semicircle
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) (fun y _ ↦mul_nonneg (sqrt_nonneg _) (error_bound T H Hh (y:=y)).1))
  · unfold semicircle
    change _≤b
    rw [←U]
    exact mul_le_mul_of_nonneg_left L (by positivity)

theorem error_identity {t h:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    semicircle (error t h)=2*h*(logProbe t h-gravityShape t):=by
  have D:Continuous (fun y:ℝ ↦sqrt (4-y^2)):=by fun_prop
  have Q:semicircle (qclip t h)=h*squared t 1:=by
    rw [semicircle_congr_support (g:=q t h) (fun _ Y ↦original_q T Y)]
    unfold q squared semicircle kernel
    have E:(∫y in (-2:ℝ)..2,sqrt (4-y^2)*(h/(t-y/2)^2))=
        h*∫y in (-2:ℝ)..2,sqrt (4-y^2)*(1/(t-(1:ℝ)*y/2)^2):=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [one_mul]
      ring
    rw [E];ring
  have F:semicircle (fun y ↦ -log (1-qclip t h y))=semicircle (fun y ↦ -log (1-q t h y)):=by
    apply semicircle_congr_support
    intro y Y
    change -log (1-qclip t h y)= -log (1-q t h y)
    rw [original_q T Y]
  have E:semicircle (error t h)=semicircle (fun y ↦ -log (1-qclip t h y))-semicircle (qclip t h):=by
    unfold semicircle
    rw [←mul_sub]
    congr 1
    simp_rw [error,mul_sub]
    exact intervalIntegral.integral_sub ((D.mul (continuous_log T H Hh)).intervalIntegrable _ _) ((D.mul (continuous_q T)).intervalIntegrable _ _)
  rw [E,F,Q,actual zero_lt_one T]
  unfold logProbe gravityShape
  field_simp [H.ne'] <;>ring

theorem exterior_bound {t h:ℝ}(T:1<t)(H:0<h)(Hh:h≤(t-1)^2/2):
    0≤logProbe t h-gravityShape t ∧
    logProbe t h-gravityShape t≤h/(t-1)^4:=by
  have E:=integral_error T H Hh
  rw [error_identity T H Hh] at E
  constructor
  · exact nonneg_of_mul_nonneg_right E.1 (mul_pos (by norm_num) H)
  · apply (mul_le_mul_iff_right₀ (show 0<2*h by positivity)).1
    calc 2*h*(logProbe t h-gravityShape t)≤2*h^2/(t-1)^4:=E.2
      _=2*h*(h/(t-1)^4):=by ring

theorem exterior_limit {t:ℝ}(T:1<t):
    Tendsto (logProbe t) (𝓝[>] (0:ℝ)) (𝓝 (gravityShape t)):=by
  have D:0<(t-1)^2/2:=by positivity
  have A:Tendsto (fun h:ℝ ↦gravityShape t+h/(t-1)^4) (𝓝[>] (0:ℝ)) (𝓝 (gravityShape t)):=by
    have H:ContinuousAt (fun h:ℝ ↦gravityShape t+h/(t-1)^4) 0:=by fun_prop
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have B:∀ᶠ h in 𝓝[>] (0:ℝ),gravityShape t≤logProbe t h ∧
      logProbe t h≤gravityShape t+h/(t-1)^4:=by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds D).filter_mono nhdsWithin_le_nhds] with h H K
    have E:=exterior_bound T H.out K.le
    constructor <;>linarith [E.1,E.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A (B.mono fun _ H ↦H.1) (B.mono fun _ H ↦H.2)

#print axioms exterior_bound
#print axioms exterior_limit
end AdS5CFT4.Localization.PilchWarnerProbeCoupling
