import AdS5CFT4.Gauge.MagneticWaveFlux
import AdS5CFT4.Gauge.MagneticHorizonMass
/-! # Control of the potentially oscillating horizon derivative
Work at s=−iω, where e^{2s r*} has unit modulus and no horizon limit is
assumed. The mass derivative is taken from Einstein's equation. The
comparison term is fixed by cancellation of the order-r source. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.HorizonMass
open MagneticHot Compact Complex Set Filter
open scoped Topology
def amplitude (C:Coeff) (s:ℂ) (r:ℝ):=mode C s (chart r)
def aux (C:Coeff) (s:ℂ) (r:ℝ):=mom C s (chart r)
def reduced (C:Coeff) (m:Warp) (c:Channel) (s:ℂ) (r:ℝ):=s*(aux C s r-(k c m r:ℂ)*amplitude C s r)
theorem amplitudeD (C:Coeff) (s:ℂ) (r:ℝ):HasDerivAt (amplitude C s) (-(chart r:ℂ)*wf C s (chart r)) r:=by
  apply ((modeD C s (chart r)).scomp r (chartD r)).congr_deriv;simp
theorem amplitude0 (C:Coeff) (s:ℂ):Tendsto (amplitude C s) (𝓝[>] 0) (𝓝 1):=by
  have C0:ContinuousAt (amplitude C s) 0:=(amplitudeD C s 0).continuousAt
  have z:amplitude C s 0=1:=by simp [amplitude,chart,mode_hor]
  rw [←z];exact C0.tendsto.mono_left nhdsWithin_le_nhds
theorem auxD {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) (s:ℂ):
    let C:=coeff bg H u c;HasDerivAt (aux C s) (-((k c m r:ℂ)*deriv (amplitude C s) r)) r:=by
  intro C;have D:=momD C s (chartPos r) (chartLt pr).le;rw [weighted_eq bg H u c (chartPos r) (chartLt pr),chartInv] at D
  apply (D.scomp r (chartD r)).congr_deriv;rw [(amplitudeD C s r).deriv];simp;ring
theorem reduced_eq {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) {s:ℂ}
    (small:Near (coeff bg H u c) s):let C:=coeff bg H u c;
    reduced C m c s r=(m.n r:ℂ)*k c m r*deriv (amplitude C s) r:=by
  intro C;have E:=constitutive bg H u c (chartPos r) (chartLt pr) small;rw [chartInv] at E
  rw [(amplitudeD C s r).deriv];unfold reduced aux amplitude;linear_combination E
theorem reduced0 {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {s:ℂ}
    (small:Near (coeff bg H u c) s):Tendsto (reduced (coeff bg H u c) m c s) (𝓝[>] 0) (𝓝 0):=by
  let C:=coeff bg H u c
  have n:Tendsto (fun r=>(m.n r:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa [H.zero,Function.comp_def] using (continuous_ofReal.continuousAt.comp H.regular.1.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have K:=((continuous_ofReal.continuousAt.comp (kj c H.regular.2.1 H.regular.2.2).continuousAt).tendsto).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have Z:Continuous chart:=by unfold chart;fun_prop
  have Q:Continuous (fun r=> -(chart r:ℂ)*wf C s (chart r)):=(continuous_ofReal.comp Z).neg.mul ((wfCont C s).comp Z)
  have L:=(n.mul K).mul ((Q.tendsto 0).mono_left nhdsWithin_le_nhds);simp only [zero_mul] at L;apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr;rw [reduced_eq bg H u c hr small,(amplitudeD C s r).deriv];rfl
def cap (m:Warp) (c:Channel) (B:ℝ):=k c m 0*strength c m B 0/2
def correction (m:Warp) (c:Channel) (B:ℝ) (s:ℂ):= -s*(cap m c B:ℂ)/(2+2*s/((deriv m.n (0:ℝ):ℝ):ℂ))
def oscillating (C:Coeff) (m:Warp) (c:Channel) (B:ℝ) (s:ℂ) (r:ℝ):=
  Compact.phase m (2*s) r*(reduced C m c s r-correction m c B s*(r:ℂ)^2)
def forcing (C:Coeff) (m:Warp) (c:Channel) (B:ℝ) (s:ℂ) (r:ℝ):=
  -s*((deriv (k c m) r/r:ℝ):ℂ)*amplitude C s r-correction m c B s*(2+2*s*((r/m.n r:ℝ):ℂ))
theorem errorD {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) {s:ℂ}
    (small:Near (coeff bg H u c) s):let C:=coeff bg H u c;
    HasDerivAt (oscillating C m c B s) (Compact.phase m (2*s) r*(r:ℂ)*forcing C m c B s r) r:=by
  intro C;let v:=amplitude C s;let j:=reduced C m c s
  have V:HasDerivAt v (deriv v r) r:=(amplitudeD C s r).differentiableAt.hasDerivAt
  have K:HasDerivAt (k c m) (deriv (k c m) r) r:=(kD bg pr c).differentiableAt.hasDerivAt
  have U:=auxD bg H u c pr s
  have J:HasDerivAt j (s*(-((k c m r:ℂ)*deriv v r)-(((deriv (k c m) r:ℝ):ℂ)*v r+(k c m r:ℂ)*deriv v r))) r:=
    (U.fun_sub (K.ofReal_comp.fun_mul V)).const_mul s
  have R:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  apply ((phaseD bg pr (2*s)).fun_mul (J.fun_sub ((R.fun_pow 2).const_mul (correction m c B s)))).congr_deriv
  change _*(j r-_)+_*(s*(_-_)-_)=_
  rw [show j r=(m.n r:ℂ)*k c m r*deriv v r from reduced_eq bg H u c pr small]
  change _ = _*(r:ℂ)*(-(s:ℂ)*((deriv (k c m) r/r:ℝ):ℂ)*v r-_*(2+2*s*((r/m.n r:ℝ):ℂ)))
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr (bg.positive r pr).1.ne',Complex.ofReal_ne_zero.mpr pr.ne'] <;>ring
theorem unit_phase (m:Warp) (ω r:ℝ):‖Compact.phase m (2*freq ω) r‖=1:=by
  rw [Compact.phase,Complex.norm_exp];simp [freq,mul_re,mul_im]
theorem force0 {m:Warp} {B ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel):
    Tendsto (forcing (coeff bg H u c) m c B (freq ω)) (𝓝[>] 0) (𝓝 0):=by
  let C:=coeff bg H u c;let s:=freq ω;let κ:=deriv m.n 0
  have den:(2:ℂ)+2*s/(κ:ℂ)≠0:=by
    intro e;have E:=congrArg Complex.re e;simp [s,freq,Complex.div_re,mul_im,mul_re] at E
  have E:=(Complex.continuous_ofReal.tendsto _).comp (radial_mass_jet bg H c)
  have R:=((Complex.continuous_ofReal.tendsto _).comp ((lapse_limit H).inv₀ H.positive.2.2.ne'))
  have S:=((E.const_mul (-s)).mul (amplitude0 C s)).sub (((tendsto_const_nhds (x:=(2:ℂ))).add (R.const_mul (2*s))).const_mul (correction m c B s))
  have z:(-s*(k c m 0*strength c m B 0/2:ℝ)*1-correction m c B s*(2+2*s*((κ⁻¹:ℝ):ℂ)))=0:=by
    rw [correction,cap];change _-(-s*_/(2+2*s/(κ:ℂ)))*(2+2*s*((κ⁻¹:ℝ):ℂ))=_
    rw [ofReal_inv,show 2+2*s*(κ:ℂ)⁻¹=2+2*s/(κ:ℂ) by ring,div_mul_cancel₀ _ den];ring
  rw [z] at S;apply S.congr';filter_upwards with r;unfold forcing;change _= -s*_ * _-_*(2+2*s*((r/m.n r:ℝ):ℂ));simp [Function.comp_def,div_eq_mul_inv];ring
#print axioms errorD
#print axioms force0
end AdS5CFT4.Gauge.MagneticShear.HorizonMass
