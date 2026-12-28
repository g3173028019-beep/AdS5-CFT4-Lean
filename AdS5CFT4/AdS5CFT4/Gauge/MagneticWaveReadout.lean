import AdS5CFT4.Gauge.MagneticWaveFlux
import AdS5CFT4.Gauge.MagneticWaveOriginal
import AdS5CFT4.Gauge.MagneticHotViscosity
/-! # Physical finite-cutoff dissipative shear response
This uses the original uncompactified metric normal derivative and the
boundary orthonormal polarizations. An arbitrary *real* contact term is
kept. The source frequency in the normalized time is ω/n∞. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Complex Set Filter
open scoped Topology ComplexConjugate
def pre {m:Warp} (u:UV m) (c:Channel) (G r:ℝ):=(u.w/qUV c u)^2/(16*Real.pi*G)/(volume4 m r/Real.exp (4*r))
def response {m:Warp} (u:UV m) (c:Channel) (G:ℝ) (C:Coeff) (ct:ℝ→ℝ→ℝ) (ω r:ℝ):ℂ:=
  (pre u c G r:ℂ)*((m.n r:ℂ)*k c m r*deriv (radialField m C (freq ω)) r/radialField m C (freq ω) r)+ct ω r
private theorem imquot (p f:ℂ):(p/f).im=(conj f*p).im/normSq f:=by
  rw [div_im];simp [mul_im];ring
private theorem quotient {m:Warp} {B r ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r)
    (small:Near (coeff bg H u c) (freq ω)) (w0:ω≠0):let C:=coeff bg H u c
    (m.n r:ℂ)*k c m r*deriv (radialField m C (freq ω)) r/radialField m C (freq ω) r=
      freq ω*mom C (freq ω) (chart r)/mode C (freq ω) (chart r):=by
  intro C
  rw [(original_rows bg H u c pr small).1.deriv]
  have n:=no_radial_node bg H u c small w0 (chartPos r) (chartLt pr).le
  obtain ⟨a,z,w⟩:=bg.positive _ pr
  have P:phase m (freq ω) r≠0:=Complex.exp_ne_zero _
  unfold radialField radialMomentum
  field_simp [P,n,Complex.ofReal_ne_zero.mpr a.ne',Complex.ofReal_ne_zero.mpr (kpos c z w).ne'] <;>ring
theorem cutoff {m:Warp} {B r ω G:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r)
    (small:Near (coeff bg H u c) (freq ω)) (w0:ω≠0) (ct:ℝ→ℝ→ℝ):let C:=coeff bg H u c;
    -(response u c G C ct ω r).im/(ω/u.n)=u.n*pre u c G r*k c m 0/normSq (mode C (freq ω) (chart r)):=by
  intro C
  have e:=flux_constant bg H u c small (chartPos r) (chartLt pr).le
  change (conj (mode C (freq ω) (chart r))*(freq ω*mom C (freq ω) (chart r))).im= -ω*k c m 0 at e
  have T:((freq ω*mom C (freq ω) (chart r))/mode C (freq ω) (chart r)).im=(-ω*k c m 0)/normSq (mode C (freq ω) (chart r)):=by rw [imquot,e]
  unfold response;rw [quotient bg H u c pr small w0,add_im,mul_im];simp only [ofReal_im,ofReal_re,zero_mul,add_zero]
  change -(pre u c G r*((freq ω*mom C (freq ω) (chart r))/mode C (freq ω) (chart r)).im)/(ω/u.n)=_
  rw [T];field_simp [w0,u.npos.ne'] <;>ring
theorem pre_uv {m:Warp} (u:UV m) (c:Channel) {G:ℝ} (g:0<G):
    Tendsto (pre u c G) atTop (𝓝 (1/(16*Real.pi*G*u.n*u.z*(qUV c u)^2))):=by
  have q:0<qUV c u:=by cases c;exact u.zpos;exact u.wpos
  have v:Tendsto (fun r=>volume4 m r/Real.exp (4*r)) atTop (𝓝 (u.n*u.z*u.w^2)):=by
    apply ((u.lapse.mul u.longitudinal).mul (u.transverse.pow 2)).congr'
    exact Eventually.of_forall fun r=>by
      change m.n r/Real.exp r*(m.z r/Real.exp r)*(m.w r/Real.exp r)^2=volume4 m r/Real.exp (4*r)
      rw [show Real.exp (4*r)=(Real.exp r)^4 by rw [←Real.exp_nat_mul];norm_num];unfold volume4;ring
  have E:=(tendsto_const_nhds (x:=(u.w/qUV c u)^2/(16*Real.pi*G))).div v (mul_pos (mul_pos u.npos u.zpos) (sq_pos_of_pos u.wpos)).ne'
  have D:(u.w/qUV c u)^2/(16*Real.pi*G)/(u.n*u.z*u.w^2)=1/(16*Real.pi*G*u.n*u.z*(qUV c u)^2):=by
    field_simp [Real.pi_ne_zero,g.ne',u.npos.ne',u.zpos.ne',u.wpos.ne',q.ne'] <;>ring
  rw [←D];exact E
#print axioms cutoff
end AdS5CFT4.Gauge.MagneticShear.Compact
