import AdS5CFT4.Perturbative.IIBCutForward
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Euclidean side of the massless threshold from the measured
spectral cut: for s=-a<0, integrate the physical spectral monomial
x^n/(x-s) over a fixed low-energy interval [0,L].
Only the low-energy dispersive piece is considered; the dispersion
prescription and possible analytic subtractions are physical input.
Actual integrals derive the s log(-s) and s⁴ log(-s) terms, not their
postulated Taylor expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Real Filter
open scoped Topology

def dispersive(n:ℕ)(L a:ℝ):ℝ:=∫ x in (0:ℝ)..L,x^n/(x+a)

theorem dispersive_integrable(n:ℕ){L a:ℝ}(hL:0≤L)(ha:0<a):
    IntervalIntegrable (fun x:ℝ=>x^n/(x+a)) volume 0 L:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hL
  apply (continuous_id.pow n).continuousOn.div (continuous_id.add continuous_const).continuousOn
  intro x hx
  exact (add_pos_of_nonneg_of_pos hx.1 ha).ne'

theorem dispersive_zero {L a:ℝ}(hL:0≤L)(ha:0<a):
    dispersive 0 L a=log (L+a)-log a:=by
  unfold dispersive
  simp only [pow_zero]
  rw [intervalIntegral.integral_comp_add_right (fun x:ℝ=>1/x) a,zero_add,
    integral_one_div_of_pos ha (by positivity),log_div (by positivity) ha.ne']

theorem dispersive_succ(n:ℕ){L a:ℝ}(hL:0≤L)(ha:0<a):
    dispersive (n+1) L a=L^(n+1)/(n+1)-a*dispersive n L a:=by
  unfold dispersive
  have I:=dispersive_integrable n hL ha
  calc
    _=∫ x in (0:ℝ)..L,x^n-a*(x^n/(x+a)):=by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hL] at hx
      field_simp [(add_pos_of_nonneg_of_pos hx.1 ha).ne']
      ring
    _=_:=by
      have P:IntervalIntegrable (fun x:ℝ=>x^n) volume 0 L:=(continuous_id.pow n).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub P (I.const_mul a),
        intervalIntegral.integral_const_mul,integral_pow]
      simp [Nat.cast_add, Nat.cast_one]

theorem threshold_one {L a:ℝ}(hL:0≤L)(ha:0<a):
    dispersive 1 L a=L-a*(log (L+a)-log a):=by
  rw [dispersive_succ 0 hL ha,dispersive_zero hL ha]
  norm_num

theorem threshold_four {L a:ℝ}(hL:0≤L)(ha:0<a):
    dispersive 4 L a=L^4/4-a*L^3/3+a^2*L^2/2-a^3*L+a^4*(log (L+a)-log a):=by
  rw [dispersive_succ 3 hL ha,dispersive_succ 2 hL ha,dispersive_succ 1 hL ha,
    threshold_one hL ha]
  push_cast
  ring

/-- The logarithmic residual is genuinely divergent at threshold. -/
theorem threshold_log_diverges {L:ℝ}(hL:0<L):
    Tendsto (fun a:ℝ=>log (L+a)-log a) (𝓝[>]0) atTop:=by
  have A:Tendsto (fun a:ℝ=>log (L+a)) (𝓝[>]0) (𝓝 (log L)):=by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (continuousAt_log hL.ne').tendsto.comp (by
      simpa using (tendsto_const_nhds (x:=L)).add (tendsto_id : Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0)))
  apply tendsto_atTop.2
  intro R
  filter_upwards [A.eventually (Ioi_mem_nhds (show log L-1<log L by linarith)),
    tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero (log L-1-R)] with a h1 h2
  change log L-1<log (L+a) at h1
  linarith

theorem threshold_one_ratio {L:ℝ}(hL:0<L):
    Tendsto (fun a:ℝ=>(L-dispersive 1 L a)/a) (𝓝[>]0) atTop:=by
  apply (threshold_log_diverges hL).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have H:0<a:=ha
  rw [threshold_one hL.le H]
  field_simp [H.ne']
  ring

theorem threshold_four_ratio {L:ℝ}(hL:0<L):
    Tendsto (fun a:ℝ=>(dispersive 4 L a-(L^4/4-a*L^3/3+a^2*L^2/2-a^3*L))/a^4) (𝓝[>]0) atTop:=by
  apply (threshold_log_diverges hL).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have H:0<a:=ha
  rw [threshold_four hL.le H]
  field_simp [H.ne']
  ring

/-- Weighted actual forward cut at s=x is π⁴ x/72. In the stated
dispersion convention, this fixes the nonanalytic coefficient, and
no analytic subtraction is needed to fabricate the logarithm. -/
theorem forward_dispersion {L a:ℝ}(hL:0≤L)(ha:0<a)(u:AdS5CFT4.Moduli.Localized.Sphere8):
    (∫ x in (0:ℝ)..L,(forwardCut (sqrt x) u).toReal/(x+a))=
      π^4/72*(L-a*(log (L+a)-log a)):=by
  rw [←threshold_one hL ha,dispersive,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  have E:∀ᵐ x:ℝ ∂volume.restrict (uIoc 0 L),0<x:=by
    rw [uIoc_of_le hL]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ h=>h.1
  filter_upwards [E] with x hx
  rw [forward_cut_exact (sqrt_pos.mpr hx),ENNReal.toReal_ofReal (by positivity),sq_sqrt hx.le]
  ring

theorem interference_dispersion {L a z:ℝ}(hL:0≤L)(ha:0<a)(hz:0≤z)(u:AdS5CFT4.Moduli.Localized.Sphere8):
    (∫ x in (0:ℝ)..L,(interferenceCut (sqrt x) (2*z) u).toReal/(x+a))=
      π^4*z/90*(L^4/4-a*L^3/3+a^2*L^2/2-a^3*L+a^4*(log (L+a)-log a)):=by
  rw [←threshold_four hL ha,dispersive,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  have E:∀ᵐ x:ℝ ∂volume.restrict (uIoc 0 L),0<x:=by
    rw [uIoc_of_le hL]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ h=>h.1
  filter_upwards [E] with x hx
  rw [first_string_interference (sqrt_pos.mpr hx) hz,ENNReal.toReal_ofReal (by positivity),sq_sqrt hx.le]
  ring

#print axioms threshold_one
#print axioms threshold_four
#print axioms threshold_log_diverges
#print axioms threshold_one_ratio
#print axioms threshold_four_ratio
#print axioms forward_dispersion
#print axioms interference_dispersion
end AdS5CFT4.Perturbative.IIBCut
