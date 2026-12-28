import AdS5CFT4.Gauge.MagneticWeakLimit
import AdS5CFT4.Gauge.MagneticWaveKubo
/-! # First nontrivial thermal suppression of the actual Kubo anisotropy
No line count or fitted curve: the coefficient is the original radial
Einstein source times a true Bose period. With the neutral thermal frame
held fixed the dimensionless variable is the *physically normalized*
magnetic field divided by the squared Hawking temperature. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticHot Compact Real Set Filter
open scoped Topology
def shearRatio {H B:ℝ} (S:State H B) (G:ℝ) (ct:Channel→ℝ→ℝ→ℝ):=
  kubo S.uv .parallel G (coeff S.bg S.hor S.uv .parallel) (ct .parallel)/
  kubo S.uv .transverse G (coeff S.bg S.hor S.uv .transverse) (ct .transverse)
theorem ratio_height {H B G:ℝ} (S:State H B) (g:0<G) (ct:Channel→ℝ→ℝ→ℝ):
    shearRatio S G ct=exp (-2*(yUV S-yIR S)):=by
  have w:=S.uv.wpos;have z:=S.uv.zpos;obtain ⟨a,b,_⟩:=S.hor.positive
  have r0:0<shape S.m 0:=div_pos a b;have r1:0<S.uv.z/S.uv.w:=div_pos z w
  have e:exp (-2*(yUV S-yIR S))=(shape S.m 0/(S.uv.z/S.uv.w))^2:=by
    rw [show -2*(yUV S-yIR S)=(yIR S-yUV S)+(yIR S-yUV S) by ring,exp_add,yIR,yUV,exp_sub,exp_log r0,exp_log r1,pow_two]
  rw [e,shearRatio,kubo_eq S.bg S.hor S.uv _ g,kubo_eq S.bg S.hor S.uv _ g];unfold viscosity
  simp only [k,qUV,shape];field_simp [w.ne',z.ne',a.ne',b.ne',pi_ne_zero,g.ne'] <;>ring
private theorem expSlope:Tendsto (fun y:ℝ=>(1-exp (-2*y))/y) (𝓝[≠] 0) (𝓝 2):=by
  have e:HasDerivAt (fun y:ℝ=>1-exp (-2*y)) 2 0:=by
    apply ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp)).congr_deriv;norm_num
  apply e.tendsto_slope.congr';filter_upwards with y;simp [slope_def_field]
theorem geometric_coefficient {H G:ℝ} (F:Branch H) (h:0<H) (g:0<G) (ct:ℕ→Channel→ℝ→ℝ→ℝ):
    Tendsto (fun n=>(1-shearRatio (F.state n) G (ct n))/(F.field n)^2) atTop (𝓝 (π^2/(96*H^4))):=by
  let d:=fun n=>yUV (F.state n)-yIR (F.state n)
  have E:Tendsto (fun n=>d n/(F.field n)^2) atTop (𝓝 (π^2/(192*H^4))):=height_coefficient F h
  have p:0<π^2/(192*H^4):=by positivity
  have N:∀ᶠ n in atTop,d n≠0:=by
    filter_upwards [E.eventually (Ioi_mem_nhds p)] with n v;change 0<d n/(F.field n)^2 at v;intro z;rw [z,zero_div] at v;exact (lt_irrefl _ v)
  have D:Tendsto d atTop (𝓝 0):=by
    have v:=E.mul (F.small.pow 2);simp only [zero_pow (by decide : 2≠0),mul_zero] at v
    apply v.congr';filter_upwards with n;change d n/(F.field n)^2*(F.field n)^2=d n;exact div_mul_cancel₀ _ (pow_ne_zero _ (F.finite n))
  have q:=expSlope.comp (tendsto_nhdsWithin_iff.mpr ⟨D,N⟩)
  have V:=q.mul E;rw [show 2*(π^2/(192*H^4))=π^2/(96*H^4) by ring] at V
  apply V.congr';filter_upwards [N] with n dn;rw [ratio_height (F.state n) g];change ((1-exp (-2*d n))/d n)*(d n/(F.field n)^2)=(1-exp (-2*d n))/(F.field n)^2
  field_simp [dn,F.finite n]
def scaledSource {H B:ℝ} (S:State H B):=B/(S.uv.w*temp S.m S.uv)^2
theorem physical_coefficient {H G:ℝ} (F:Branch H) (h:0<H) (g:0<G) (ct:ℕ→Channel→ℝ→ℝ→ℝ)
    (thermal:Tendsto (fun n=>(F.state n).uv.w*temp (F.state n).m (F.state n).uv) atTop (𝓝 (H/π))):
    Tendsto (fun n=>(1-shearRatio (F.state n) G (ct n))/(scaledSource (F.state n))^2) atTop (𝓝 (1/(96*π^2))):=by
  have E:=(geometric_coefficient F h g ct).mul (thermal.pow 4)
  have e:π^2/(96*H^4)*(H/π)^4=1/(96*π^2):=by field_simp [pi_ne_zero,h.ne'] <;>ring
  rw [e] at E;apply E.congr';filter_upwards with n
  unfold scaledSource;change (_/(F.field n)^2)*(_)^4=_/(_/(_)^2)^2;ring_nf;simp
#print axioms geometric_coefficient
#print axioms physical_coefficient
end AdS5CFT4.Gauge.MagneticShear.WeakB
