import AdS5CFT4.Localization.StrongCoupling
/-! # N=2* effective Wigner strong saddle and its true perimeter
The leading strong-coupling matrix-saddle density in arXiv:1301.1597,
eqs. (2.11)--(2.15), has width μ_R = √[λ(1+(MR)²)]/(2πR).
It is used ONLY as a selected leading effective model, not as the
exact finite R, λ interacting saddle. We do not assert domination
of the full massive one-loop kernel near its resonance points.
For the genuine normalized semicircle Laplace observable of that
model we prove the actual logarithmic large-radius limit. The
parameter λ here is the positive strong-coupling scale in this
effective model. The result is not a fixed-λ full decompactification
theorem for the original interacting QFT.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerEffectiveGauge

def width(M lam R:ℝ):ℝ:=sqrt lam*sqrt (1+(M*R)^2)/(2*π*R)
def scale(M lam R:ℝ):ℝ:=sqrt lam*sqrt (1+(M*R)^2)
def effectiveLoop(M lam R:ℝ):ℝ:=
  semicircle (fun y ↦exp (scale M lam R/2*y))
def W(u:ℝ):ℝ:=besselRatio ((u/2)^2)
def normalized(u:ℝ):ℝ:=u*sqrt u*exp (-u)*W u

theorem normalized_limit:Tendsto normalized atTop (𝓝 (sqrt (2/π))):=planar_strong_edge

theorem log_rate:Tendsto (fun u:ℝ ↦log (W u)/u) atTop (𝓝 1):=by
  have H0:0<sqrt (2/π):=by positivity
  have L:= (continuousAt_log H0.ne').tendsto.comp normalized_limit
  have Q:Tendsto (fun u:ℝ ↦log (normalized u)/u) atTop (𝓝 0):=by
    simpa [Function.comp_apply,div_eq_mul_inv] using L.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have J:Tendsto (fun u:ℝ ↦log u/u) atTop (𝓝 0):=by
    simpa using tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero
  apply (show Tendsto (fun u:ℝ ↦1+log (normalized u)/u-(3/2)* (log u/u))
      atTop (𝓝 1) by simpa using (tendsto_const_nhds.add Q).sub (J.const_mul (3/2))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),normalized_limit.eventually (lt_mem_nhds H0)] with u U N
  have S:0<sqrt u:=sqrt_pos.2 U
  have P:0<W u:=by
    apply pos_of_mul_pos_right _ (show 0≤u*sqrt u*exp (-u) by positivity)
    exact N
  have T:log (sqrt u)=log u/2:=by
    exact log_sqrt U.le 
  unfold normalized
  rw [log_mul (by positivity) P.ne',log_mul (by positivity) (exp_ne_zero _),
    log_mul U.ne' S.ne',log_exp,T]
  field_simp [U.ne'] <;>ring

theorem width_limit {M lam:ℝ}(M0:0<M)(L0:0<lam):
    Tendsto (width M lam) atTop (𝓝 (M*sqrt lam/(2*π))):=by
  have X:Tendsto (fun R:ℝ ↦R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:Tendsto (fun R:ℝ ↦sqrt ((R⁻¹)^2+M^2)) atTop (𝓝 M):=by
    have T:=((X.pow 2).add (tendsto_const_nhds (x:=M^2))).sqrt
    simpa [sqrt_sq_eq_abs,abs_of_pos M0] using T
  apply (show Tendsto (fun R:ℝ ↦sqrt lam*sqrt ((R⁻¹)^2+M^2)/(2*π))
      atTop (𝓝 (M*sqrt lam/(2*π))) by simpa [mul_comm] using (H.const_mul (sqrt lam)).div_const (2*π)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  have E:sqrt (1+(M*R)^2)=R*sqrt ((R⁻¹)^2+M^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    rw [show (R*sqrt ((R⁻¹)^2+M^2))^2=R^2*(sqrt ((R⁻¹)^2+M^2))^2 by ring,sq_sqrt (by positivity :0≤(R⁻¹)^2+M^2)]
    field_simp [P.ne'] <;>ring
  unfold width;rw [E];field_simp [P.ne',Real.pi_ne_zero] <;>ring

theorem scale_top {M lam:ℝ}(M0:0<M)(L0:0<lam):
    Tendsto (scale M lam) atTop atTop:=by
  apply tendsto_atTop_mono' atTop
    (f₁:=fun R:ℝ ↦(sqrt lam*M)*R)
    ?_ (tendsto_id.const_mul_atTop (mul_pos (sqrt_pos.2 L0) M0))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  unfold scale
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (le_sqrt (by positivity) (by positivity)).2
  linarith

theorem effective_perimeter {M lam:ℝ}(M0:0<M)(L0:0<lam):
    Tendsto (fun R:ℝ ↦log (effectiveLoop M lam R)/(2*π*R))
      atTop (𝓝 (M*sqrt lam/(2*π))):=by
  have L:= (log_rate.comp (scale_top M0 L0)).mul (width_limit M0 L0)
  rw [one_mul] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  have D:0<scale M lam R:=by unfold scale;positivity
  simp only [Function.comp_apply,effectiveLoop,semicircle_laplace,W]
  unfold width
  rw [←scale]
  field_simp [D.ne',P.ne',Real.pi_ne_zero] <;>ring

#print axioms log_rate
#print axioms width_limit
#print axioms effective_perimeter
end AdS5CFT4.Localization.PilchWarnerEffectiveGauge
