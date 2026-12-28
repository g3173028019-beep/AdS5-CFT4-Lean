import AdS5CFT4.Gauge.ROpticalSpectralFlux
import AdS5CFT4.Gauge.ROpticalGammaShape

/-! # All positive real frequencies: the physical R-current optical conductivity
The UV limit of Im(J/A)/ω is the steady dissipative conductivity of the
actual horizon-regular Maxwell solution. The result is exact throughout
the real axis at k=0 in the neutral two-derivative black-brane theory. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set Real
open scoped Topology

def opticalConductivity (L H g2 w:ℝ):=RCurrent.sigmaDC L H g2*spectralShape w
theorem measured_AC {L H g2 w:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (hw:0<w):
    Tendsto (dissipative L H g2 w) atTop (𝓝 (opticalConductivity L H g2 w)):=by
  have f:=absorption hL hH hg hw.ne';rw [div_eq_mul_inv,exact_shape hw] at f;exact f

theorem hyper_gap (u:ℝ):Real.cosh u-Real.cos u=2*(Real.sinh (u/2)^2+Real.sin (u/2)^2):=by
  rw [show u=2*(u/2) by ring,Real.cosh_two_mul,Real.cos_two_mul']
  rw [show 2*(u/2)/2=u/2 by ring]
  nlinarith [Real.sin_sq_add_cos_sq (u/2),Real.cosh_sq_sub_sinh_sq (u/2)]
private theorem hs0:Tendsto (fun u:ℝ=>Real.sinh u/u) (𝓝[≠] 0) (𝓝 1):=by
  have q:= (Real.hasDerivAt_sinh 0).tendsto_slope
  rw [Real.cosh_zero] at q;apply q.congr';filter_upwards with u;rw [slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
private theorem sc0:Tendsto (fun u:ℝ=>Real.sin u/u) (𝓝[≠] 0) (𝓝 1):=by
  have q:=(Real.hasDerivAt_sin 0).tendsto_slope
  rw [Real.cos_zero] at q;apply q.congr';filter_upwards with u;rw [slope_def_field,Real.sin_zero,sub_zero,sub_zero]
private theorem mulpun {c:ℝ} (n:c≠0):Tendsto (fun t:ℝ=>c*t) (𝓝[≠] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have t:Continuous (fun x:ℝ=>c*x):=continuous_const.mul continuous_id
    simpa only [mul_zero] using t.continuousAt (x:=0) |>.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with t h;exact mul_ne_zero n h
theorem infrared_shape:Tendsto spectralShape (𝓝[≠] 0) (𝓝 1):=by
  have P:=mulpun (c:=Real.pi) Real.pi_ne_zero
  have p:=mulpun (c:=Real.pi/2) (by positivity)
  have t:=hs0.comp P
  have h:=(hs0.comp p).pow 2;have s:=(sc0.comp p).pow 2
  have E:=t.div ((h.add s).div_const 2) (by norm_num)
  norm_num at E;apply E.congr';filter_upwards [self_mem_nhdsWithin] with w n;change w≠0 at n
  change ((Real.sinh (π*w)/(π*w))/(((Real.sinh (π/2*w)/(π/2*w))^2+(Real.sin (π/2*w)/(π/2*w))^2)/2))=_
  unfold spectralShape;rw [hyper_gap,show π*w/2=π/2*w by ring]
  let a:=Real.sinh (π/2*w);let b:=Real.sin (π/2*w)
  change _=π*w*Real.sinh (π*w)/(2*(a^2+b^2))
  have ex:a≠0:=by unfold a;rw [ne_eq,Real.sinh_eq_zero];exact mul_ne_zero (by positivity) n
  have z:a^2+b^2≠0:=by positivity
  change ((Real.sinh (π*w)/(π*w))/(((a/(π/2*w))^2+(b/(π/2*w))^2)/2))=_
  field_simp [z,n,Real.pi_ne_zero]
#print axioms measured_AC
#print axioms infrared_shape
end AdS5CFT4.Gauge.ROptics.Source
