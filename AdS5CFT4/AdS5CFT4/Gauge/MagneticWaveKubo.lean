import AdS5CFT4.Gauge.MagneticWaveReadout
/-! # Genuine ordered anisotropic Kubo limit of the hot magnetic plasma
First send the actual cutoff to the AdS boundary at fixed nonzero real
frequency. Only then take the proper-frequency limit. No exchange of limits,
real contact subtraction choice, global hot-background shooting theorem or
quantum finite-coupling claim is part of this result. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Complex Set Filter
open scoped Topology
def AC {m:Warp} (u:UV m) (c:Channel) (G:ℝ) (C:Coeff) (ω:ℝ):=viscosity u c G/normSq (mode C (freq ω) 0)
theorem uv {m:Warp} {B G ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (g:0<G) (nn:ω≠0)
    (small:Near (coeff bg H u c) (freq ω)) (src:mode (coeff bg H u c) (freq ω) 0≠0) (ct:ℝ→ℝ→ℝ):
    let C:=coeff bg H u c;Tendsto (fun r=> -(response u c G C ct ω r).im/(ω/u.n)) atTop (𝓝 (AC u c G C ω)):=by
  intro C
  have U:Tendsto (fun r=>mode C (freq ω) (chart r)) atTop (𝓝 (mode C (freq ω) 0)):=(modeD C _ 0).continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  have E:=(((pre_uv u c g).const_mul u.n).mul_const (k c m 0)).div ((Complex.continuous_normSq.tendsto _).comp U)
    (normSq_pos.mpr src).ne'
  have d:u.n*(1/(16*Real.pi*G*u.n*u.z*(qUV c u)^2))*k c m 0=viscosity u c G:=by
    have q:0<qUV c u:=by cases c;exact u.zpos;exact u.wpos
    unfold viscosity;field_simp [Real.pi_ne_zero,g.ne',u.npos.ne',u.zpos.ne',q.ne'] <;>ring
  rw [d] at E;apply E.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (cutoff bg H u c hr small nn ct).symm
theorem cFreq:Tendsto freq (𝓝[>] (0:ℝ)) (𝓝 0):=by
  unfold freq;simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.const_mul (-Complex.I)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem AC_zero {m:Warp} (u:UV m) (c:Channel) (G:ℝ) (C:Coeff):
    Tendsto (AC u c G C) (𝓝[>] (0:ℝ)) (𝓝 (viscosity u c G)):=by
  have U:=(mode_uv C).comp cFreq
  have D:=(Complex.continuous_normSq.tendsto (1:ℂ)).comp U
  simpa only [AC,Pi.div_def,Complex.normSq_one,div_one,Function.comp_def] using! (tendsto_const_nhds (x:=viscosity u c G)).div D (by simp)
def kubo {m:Warp} (u:UV m) (c:Channel) (G:ℝ) (C:Coeff) (ct:ℝ→ℝ→ℝ):=
  limUnder (𝓝[>] (0:ℝ)) fun ω=>limUnder atTop fun r=> -(response u c G C ct ω r).im/(ω/u.n)
theorem kubo_eq {m:Warp} {B G:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (g:0<G) (ct:ℝ→ℝ→ℝ):
    kubo u c G (coeff bg H u c) ct=viscosity u c G:=by
  let C:=coeff bg H u c
  unfold kubo;apply Tendsto.limUnder_eq;apply (AC_zero u c G C).congr'
  filter_upwards [self_mem_nhdsWithin,cFreq.eventually (eventually_near C),((mode_uv C).comp cFreq).eventually_ne one_ne_zero] with ω nw h s
  exact (uv bg H u c g (show 0<ω from nw).ne' h s ct).limUnder_eq.symm
theorem two_Kubo {m:Warp} {B G:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (b:B≠0) (g:0<G) (ct:Channel→ℝ→ℝ→ℝ):
    let η:=fun c=>kubo u c G (coeff bg H u c) (ct c)
    η .transverse/entropy m u G=1/(4*Real.pi) ∧ η .parallel/entropy m u G=(shape m 0/(u.z/u.w))^2/(4*Real.pi) ∧
      0<η .parallel ∧ η .parallel<η .transverse:=by
  dsimp only;simp only [kubo_eq bg H u _ g];exact directional_viscosities bg H u b g
#print axioms kubo_eq
#print axioms two_Kubo
end AdS5CFT4.Gauge.MagneticShear.Compact
