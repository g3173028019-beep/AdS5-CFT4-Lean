import AdS5CFT4.Gauge.HYProbeBasis
import AdS5CFT4.Gauge.HYMetricReadout
/-! # The actual cutoff Brown–York shear subtraction
In r_h=L=1 units, t=1/r. At the local rest point γ_xy=r²Π; the
radial shift one-form is −u. In these stationary jets
Γᵛ_xy=[(1+z)F_c−zt]/(1−t⁴). The finite answer follows after retaining
this genuine shift in K_xy; dropping it leaves an r² divergence.
This file treats the extrinsic and cosmological terms. The intrinsic
boundary-curvature counterterm is a separate local contribution. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.BY
open EJ Real Filter Set Row
open scoped Topology
def area (t:ℝ):=Real.sqrt (1-t^4)
def traceK (t:ℝ):=(4-2*t^4)/area t
def connV (z t:ℝ):=((1+z)*Fc t-z*t)/(1-t^4)
def M (z t:ℝ):=probe z (metricC shear2 t) (metricC mixed t) (metricC vortex2 t)
def R (z t:ℝ):=probe z (residual shear2 t) (residual mixed t) (residual vortex2 t)
def extrinsicXY (z t:ℝ):=area t/(2*t)*(2*M z t/t-deriv (M z) t+2*connV z t)
def cutoff (z t:ℝ):=2/t^2*(-extrinsicXY z t+(traceK t-3)*(M z t/t^2))
theorem ct2 (z:ℝ):probe z (ct shear2) (ct mixed) (ct vortex2)=2:=by norm_num [ct,probe,strength] <;>ring
private theorem derivative {t:ℝ} (h:t∈Ioo (0:ℝ) 1) (z:ℝ):
    HasDerivAt (M z) ((2*t+t^3*R z t)/(1-t^4)) t:=by
  have ab:=((cgrad shear2 h).const_mul (strength z shear2)).add ((cgrad mixed h).const_mul (strength z mixed))
  apply (ab.add ((cgrad vortex2 h).const_mul (strength z vortex2))).congr_deriv
  have nn:1-t^4≠0:=sub_ne_zero.mpr (pow_lt_one₀ h.1.le h.2 (n:=4) (by decide)).ne'
  have v:=ct2 z;unfold probe at v;unfold R probe grad
  linear_combination (norm:=(field_simp [nn] <;>ring)) (t/(1-t^4))*v
theorem trace_identity {t:ℝ} (h:t∈Ioo (0:ℝ) 1): (traceK t-3-area t)/t^4=(3/(1+area t)-1)/area t:=by
  have nn:0<1-t^4:=sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (n:=4) (by decide))
  have A:0<area t:=Real.sqrt_pos.mpr nn
  have e:(area t)^2=1-t^4:=Real.sq_sqrt nn.le
  have v:1-area t=t^4/(1+area t):=by rw [eq_div_iff (show 1+area t≠0 by positivity)];linear_combination -e
  calc (traceK t-3-area t)/t^4=(3*(1-area t)-t^4)/(area t*t^4):=by unfold traceK;field_simp [A.ne',h.1.ne'];linear_combination -e
    _= _:=by rw [v];field_simp [h.1.ne',A.ne',show 1+area t≠0 by positivity] <;>ring
theorem finite_identity (z:ℝ) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    cutoff z t=(R z t-2*(1+z)*((Fc t-t)/t^3))/area t + 2*((3/(1+area t)-1)/area t)*M z t:=by
  have nn:0<1-t^4:=sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (n:=4) (by decide))
  have A:0<area t:=Real.sqrt_pos.mpr nn
  have e:(area t)^2=1-t^4:=Real.sq_sqrt nn.le
  rw [←trace_identity h,cutoff,extrinsicXY,(derivative h z).deriv,connV,←e]
  field_simp [A.ne',h.1.ne'];ring
theorem limit (z:ℝ):Tendsto (cutoff z) (𝓝[>] 0)
    (𝓝 (probe z (transport shear2) (transport mixed) (transport vortex2))):=by
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have a:Tendsto area (𝓝[>] 0) (𝓝 1):=by
    unfold area;simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (t.pow 4)).sqrt
  have m0:Tendsto (M z) (𝓝[>] 0) (𝓝 0):=by
    have q:=(((metric_uv shear2).const_mul (strength z shear2)).add ((metric_uv mixed).const_mul (strength z mixed))).add ((metric_uv vortex2).const_mul (strength z vortex2))
    unfold M probe;simpa only [mul_zero,add_zero] using q
  have re:Tendsto (R z) (𝓝[>] 0) (𝓝 (probe z (transport shear2) (transport mixed) (transport vortex2))):=
    (((residual_limit shear2).const_mul (strength z shear2)).add ((residual_limit mixed).const_mul (strength z mixed))).add ((residual_limit vortex2).const_mul (strength z vortex2))
  have fr:Tendsto (fun t:ℝ=>(Fc t-t)/t^3) (𝓝[>] 0) (𝓝 0):=by
    have v:=first_coefficient.mul t;simp only [mul_zero] at v;apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu;change 0<u at hu;field_simp [hu.ne']
  have e:=((re.sub (fr.const_mul (2*(1+z)))).div a one_ne_zero).add (((((tendsto_const_nhds (x:=(3:ℝ))).div (a.const_add 1) (by norm_num)).sub_const 1).div a one_ne_zero).const_mul 2 |>.mul m0)
  simp only [mul_zero,sub_zero,add_zero,div_one] at e;apply e.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1))] with u h k;exact (finite_identity z ⟨h,k⟩).symm
#print axioms finite_identity
#print axioms limit
end AdS5CFT4.Gauge.FluidGravity.BY
