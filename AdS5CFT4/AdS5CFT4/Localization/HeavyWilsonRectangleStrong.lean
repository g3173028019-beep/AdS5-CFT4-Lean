import AdS5CFT4.Localization.HeavyWilsonRectangleRank
import AdS5CFT4.Localization.StrongCoupling
/-! Ordered limit: first the genuine N→∞ rectangular heavy sector
at each fixed λ, THEN λ→∞. The lower sea becomes exponentially
subleading at fixed μ>0. No claim of a computed interacting F1
saddle on the LLM annulus or of exchanging these limits. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.HeavyWilsonRectangle

def edgeScale(c L:ℝ):ℝ:=(sqrt c*L)*sqrt (sqrt c*L)*exp (-(sqrt c*L))
theorem sea_edge{c:ℝ}(C:0<c):
    Tendsto (fun L:ℝ↦edgeScale c L*besselRatio ((L/2)^2*c)) atTop (𝓝 (sqrt (2/π))):=by
  have T:=planar_strong_edge.comp (tendsto_id.const_mul_atTop (sqrt_pos.mpr C))
  apply T.congr'
  filter_upwards with L
  simp only [Function.comp_apply,id_eq,edgeScale]
  rw [show (sqrt c*L/2)^2=(L/2)^2*c by rw [mul_div_assoc,mul_pow,sq_sqrt C.le];ring]
theorem inner_suppressed{c d:ℝ}(C:0<c)(D:c<d):
    Tendsto (fun L:ℝ↦edgeScale d L*besselRatio ((L/2)^2*c)) atTop (𝓝 0):=by
  have S:0<sqrt c:=sqrt_pos.mpr C
  have T:0<sqrt d:=sqrt_pos.mpr (C.trans D)
  have H:sqrt c<sqrt d:=sqrt_lt_sqrt C.le D
  let factor:ℝ:=sqrt d*sqrt (sqrt d)/(sqrt c*sqrt (sqrt c))
  have Z:Tendsto (fun L:ℝ↦exp ((sqrt c-sqrt d)*L)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr H)).mpr tendsto_id)
  have V:=((sea_edge C).mul Z).const_mul factor
  simp only [mul_zero] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L P
  unfold factor edgeScale
  rw [sqrt_mul S.le,sqrt_mul T.le,show -(sqrt d*L)= -(sqrt c*L)+(sqrt c-sqrt d)*L by ring,exp_add]
  field_simp [S.ne',(sqrt_pos.mpr S).ne']

theorem exact_strong{μ:ℝ}(M:0<μ):
    Tendsto (fun L:ℝ↦edgeScale (μ+1) L*limit μ ((L/2)^2)) atTop (𝓝 ((μ+1)*sqrt (2/π))):=by
  have C:0<μ+1:=by positivity
  have A:=(sea_edge C).const_mul (μ+1)
  have B:=(inner_suppressed M (by linarith:μ<μ+1)).const_mul μ
  have H:=A.sub B
  simp only [mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards with L
  unfold limit
  ring
/-- Positive asymptotic and literal classical exponential rate. -/
theorem ordered_log{μ:ℝ}(M:0<μ):
    Tendsto (fun L:ℝ↦log (limit μ ((L/2)^2))/L) atTop (𝓝 (sqrt (μ+1))):=by
  have C:0<μ+1:=by positivity
  have S:0<sqrt (μ+1):=sqrt_pos.mpr C
  have A:=exact_strong M
  have E:0<(μ+1)*sqrt (2/π):=by positivity
  have P:∀ᶠ L:ℝ in atTop,0<edgeScale (μ+1) L*limit μ ((L/2)^2):=A (Ioi_mem_nhds E)
  have T:Tendsto (fun L:ℝ↦log (edgeScale (μ+1) L*limit μ ((L/2)^2))/L) atTop (𝓝 0):=by
    have B:=(continuousAt_log E.ne').tendsto.comp A
    simpa only [Function.comp_apply,mul_zero,div_eq_mul_inv] using B.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have Q:Tendsto (fun L:ℝ↦log (L)/L) atTop (𝓝 0):=by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have Z:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have V:=(T.sub (Q.const_mul (3/2))).sub (Z.const_mul ((3/2)*log (sqrt (μ+1))))
  have H:=V.const_add (sqrt (μ+1))
  simp only [mul_zero,sub_zero,add_zero] at H
  apply H.congr'
  filter_upwards [P,eventually_gt_atTop (0:ℝ)] with L P Lpos
  have D:0<edgeScale (μ+1) L:=by unfold edgeScale;positivity
  have F:0<limit μ ((L/2)^2):=pos_of_mul_pos_right P D.le
  change sqrt (μ+1)+(log (edgeScale (μ+1) L*limit μ ((L/2)^2))/L-(3/2)*(log L/L)-(3/2)*log (sqrt (μ+1))*L⁻¹)=log (limit μ ((L/2)^2))/L
  rw [log_mul D.ne' F.ne']
  unfold edgeScale
  rw [log_mul (by positivity : (sqrt (μ+1)*L)*sqrt (sqrt (μ+1)*L)≠0) (exp_ne_zero _),
      log_exp,log_mul (by positivity :sqrt (μ+1)*L≠0) (by positivity : sqrt (sqrt (μ+1)*L)≠0),
      log_sqrt (mul_nonneg S.le Lpos.le),log_mul S.ne' Lpos.ne']
  field_simp [Lpos.ne'];ring
#print axioms exact_strong
#print axioms ordered_log
end AdS5CFT4.Localization.HeavyWilsonRectangle
