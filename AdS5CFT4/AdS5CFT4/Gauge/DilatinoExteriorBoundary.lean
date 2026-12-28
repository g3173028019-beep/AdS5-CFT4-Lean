import AdS5CFT4.Gauge.DilatinoExteriorCurrent
/-! Explicit exterior lapse and both genuine radial work limits.
The selected UV branch is p=o(1/r), q=o(1), as satisfied by
the light normalizable massive spinor in the regular EF frame.
No differentiation of asymptotic symbols. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Set Filter
open DilatinoPole (commonFactor actual_factorization factor_positive)
open AdS5CFT4.Moduli.Black (lapse lapse_derivative)
open scoped Topology
theorem lapse_pos{L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):0<lapse L H r:=by
  rw [(actual_factorization (H:=H) hl (hh.trans hr)).1]
  exact mul_pos (sub_pos.mpr hr) (factor_positive hl hh (hh.trans hr))
theorem lapse_upper{L H r:ℝ}(hl:0<L):lapse L H r≤r^2/L^2:=by
  unfold lapse
  apply div_le_div_of_nonneg_right _ (_root_.sq_nonneg L)
  exact sub_le_self _ (div_nonneg (by positivity) (_root_.sq_nonneg _))
theorem lapse_lower{L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    (2*H/L^2)*(r-H)≤lapse L H r:=by
  have rp:=hh.trans hr
  rw [(actual_factorization (H:=H) hl rp).1]
  rw [mul_comm (r-H) (commonFactor L H r)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  unfold commonFactor
  apply (le_div_iff₀ (by positivity:0<L^2*r^2)).mpr
  field_simp [hl.ne',rp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (_root_.sq_nonneg r),mul_nonneg (by positivity:0≤r+H) (_root_.sq_nonneg H)]
theorem sq_cont:Continuous sq:=by
  unfold sq
  exact (continuous_re.pow 2).add (continuous_im.pow 2)
theorem sq_real_mul(a:ℝ)(z:ℂ):sq ((a:ℂ)*z)=a^2*sq z:=by
  unfold sq;simp [mul_re,mul_im];ring
structure UVData {L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s) where
  p0:Tendsto (fun r:ℝ=>(r:ℂ)*M.p r) atTop (𝓝 0)
  q0:Tendsto M.q atTop (𝓝 0)
structure HorizonData {L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s) where
  pH : ℂ
  qH : ℂ
  pLim : Tendsto M.p (𝓝[>] H) (𝓝 pH)
  qLim : Tendsto M.q (𝓝[>] H) (𝓝 qH)
theorem UV_flux{L H m k e:ℝ}{s:ℂ}{M:Mode L H m k e s}(U:UVData M)(hl:0<L)(hh:0<H):
    Tendsto (flux M) atTop (𝓝 0):=by
  have Q:Tendsto (fun t=>sq (M.q t)) atTop (𝓝 0):=by
    simpa [sq,Function.comp_def] using sq_cont.continuousAt.tendsto.comp U.q0
  have B:Tendsto (fun t:ℝ=>sq ((t:ℂ)*M.p t)/L^2) atTop (𝓝 0):=by
    simpa [sq,Function.comp_def] using (sq_cont.continuousAt.tendsto.comp U.p0).div_const (L^2)
  have A:Tendsto (fun t=>lapse L H t*sq (M.p t)) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ B
    · filter_upwards [eventually_gt_atTop H] with t ht
      exact mul_nonneg (lapse_pos hl hh ht).le (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop H] with t ht
      rw [sq_real_mul,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (lapse_upper hl) (sq_nonneg _)
  unfold flux
  simpa only [sub_zero] using A.sub Q
theorem IR_flux{L H m k e:ℝ}{s:ℂ}{M:Mode L H m k e s}(D:HorizonData M)(hl:0<L)(hh:0<H):
    Tendsto (flux M) (𝓝[>] H) (𝓝 (-sq D.qH)):=by
  have P:=sq_cont.continuousAt.tendsto.comp D.pLim
  have Q:=sq_cont.continuousAt.tendsto.comp D.qLim
  have F:Tendsto (lapse L H) (𝓝[>] H) (𝓝 0):=by
    simpa [(DilatinoPole.true_horizon_lapse hl hh).1] using
      ((lapse_derivative L H hh).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi H)))
  unfold flux
  simpa only [Function.comp_def,zero_mul,zero_sub] using (F.mul P).sub Q
#print axioms UV_flux
#print axioms IR_flux
end AdS5CFT4.Gauge.DilatinoExterior
