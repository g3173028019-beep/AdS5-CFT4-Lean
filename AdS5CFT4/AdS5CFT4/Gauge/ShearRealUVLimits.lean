import AdS5CFT4.Gauge.ShearRealUVEquation
/-! # True UV source and absorptive renormalization limits
Retain both the leading s² source term and the logarithmic remainder.
The local divergence is real after division by the same complex source.
The two limits s⁻²(φ−src)→α·src and s²J→2α·src ensure the
cutoff-independent imaginary flux is not changed by the subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
attribute [local irreducible] uvData source sourceD extn
theorem us_cont (B:Band):Continuous (us B):=continuous_const.mul continuous_id
theorem uTensor_cont (ω:ℝ) (B:Band) (src:ℂ) (V:X):Continuous (uTensor ω B src V):=
  (continuous_const.mul (Complex.continuous_ofReal.comp (source_cont ω |>.comp (us_cont B)))).add
    (((Complex.continuous_ofReal.comp (us_cont B)).pow 4).mul (ext_cont V.1))
theorem uSlope_cont (ω:ℝ) (B:Band) (src:ℂ) (V:X):Continuous (uSlope ω B src V):=by
  have U:=Complex.continuous_ofReal.comp (us_cont B)
  have P:=Complex.continuous_ofReal.comp ((sourceD_cont ω).comp (us_cont B))
  unfold uSlope
  exact ((continuous_const.mul P).add (continuous_const.mul ((U.pow 3).mul (ext_cont V.1)))).add
    (((U.pow 4).mul (ext_cont V.2)).div_const _)
theorem uCanon_contAt (ω:ℝ) (B:Band) (src:ℂ) (V:X) {u:ℝ} (h:0<u):ContinuousAt (uCanon ω B src V) u:=by
  have U:=Complex.continuous_ofReal.comp (us_cont B)
  have F:Continuous (fun x:ℝ=>(black (us B x):ℂ)):=Complex.continuous_ofReal.comp (continuous_const.sub ((us_cont B).pow 4))
  exact (F.continuousAt.div (U.pow 3).continuousAt (pow_ne_zero _ (ofReal_ne_zero.mpr (us_pos B h).ne'))).mul (uSlope_cont ω B src V).continuousAt
theorem us_zero (B:Band):us B 0=0:=by simp [us]
theorem us_limit (B:Band):Tendsto (fun x:ℝ=>(us B x:ℂ)) (𝓝[>] 0) (𝓝 0):=by
  have c:Continuous (fun x:ℝ=>(us B x:ℂ)):=Complex.continuous_ofReal.comp (us_cont B)
  simpa only [us_zero,ofReal_zero] using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem black_limit (B:Band):Tendsto (fun x:ℝ=>(black (us B x):ℂ)) (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous (fun x:ℝ=>(black (us B x):ℂ)):=Complex.continuous_ofReal.comp (continuous_const.sub ((us_cont B).pow 4))
  simpa only [us_zero,black,zero_pow (by decide:4≠0),sub_zero,ofReal_one] using (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem rlog_limit (B:Band):Tendsto (fun x:ℝ=>(rlog (us B x):ℂ)) (𝓝[>] 0) (𝓝 0):=by
  have C:Continuous (fun x:ℝ=>(rlog (us B x):ℂ)):=Complex.continuous_ofReal.comp (rlog_cont.comp (us_cont B))
  simpa only [us_zero,rlog,zero_mul,ofReal_zero] using (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem remainder_limit {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V):
    Tendsto (extn V.1) (𝓝[>] (0:ℝ)) (𝓝 vev) ∧ Tendsto (extn V.2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have a:=uv_tip L
  have N:extn V.1 0=vev:=(ext_val _ zero).trans a.1
  have Z:extn V.2 0=0:=(ext_val _ zero).trans a.2
  exact ⟨by simpa only [N] using ((ext_cont V.1).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),
    by simpa only [Z] using ((ext_cont V.2).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))⟩
theorem uTensor_limit (ω:ℝ) (B:Band) (src:ℂ) (V:X):
    Tendsto (uTensor ω B src V) (𝓝[>] (0:ℝ)) (𝓝 src):=by
  have e:uTensor ω B src V 0=src:=by simp [uTensor,us,source_at_zero]
  simpa only [e] using ((uTensor_cont ω B src V).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem uTensor2_limit {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V):
    Tendsto (fun x=>(uTensor ω B src V x-src)/(us B x:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (src*(alpha ω:ℂ))):=by
  have A:=us_limit B;have R:=rlog_limit B
  have N:=(remainder_limit L).1
  have C:=((((A.mul R).const_mul (beta ω:ℂ)).const_add (alpha ω:ℂ)).const_mul src).add ((A.pow 2).mul N)
  simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide:2≠0)] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uTensor source;push_cast
  field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne'] <;>ring
theorem uCanon2_limit {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V):
    Tendsto (fun x=>(us B x:ℂ)^2*uCanon ω B src V x) (𝓝[>] (0:ℝ)) (𝓝 (2*(alpha ω:ℂ)*src)):=by
  have A:=us_limit B;have R:=rlog_limit B;have F:=black_limit B
  obtain ⟨N,Z⟩:=remainder_limit L
  have C:=F.mul (((((A.mul ((R.const_mul 4).add A)).const_mul (beta ω:ℂ)).const_add (2*(alpha ω:ℂ))).const_mul src).add
      (((A.pow 2).mul N).const_mul 4) |>.add (((A.pow 3).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_div,one_mul] at C
  have D:Tendsto (fun x=>(black (us B x):ℂ)*(src*(2*(alpha ω:ℂ)+(beta ω:ℂ)*(us B x:ℂ)*(4*(rlog (us B x):ℂ)+(us B x:ℂ)))+4*(us B x:ℂ)^2*extn V.1 x+(us B x:ℂ)^3*extn V.2 x/(B.a:ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 (2*(alpha ω:ℂ)*src)):=by convert C using 1 <;>first | (funext x;ring) | ring
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uCanon uSlope sourceD;push_cast
  field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem normal4_limit {ω:ℝ} {B:Band} {vev:ℂ} {V:X} (L:Law 4 (uvData ω B 0 vev) V):
    Tendsto (fun x=>uTensor ω B 0 V x/(us B x:ℂ)^4) (𝓝[>] (0:ℝ)) (𝓝 vev):=by
  apply (remainder_limit L).1.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uTensor;simp only [zero_mul,zero_add];field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne']
theorem normalCanon_limit {ω:ℝ} {B:Band} {vev:ℂ} {V:X} (L:Law 4 (uvData ω B 0 vev) V):
    Tendsto (uCanon ω B 0 V) (𝓝[>] (0:ℝ)) (𝓝 (4*vev)):=by
  obtain ⟨N,Z⟩:=remainder_limit L
  have C:=(black_limit B).mul ((N.const_mul 4).add (((us_limit B).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_div,one_mul,add_zero] at C
  apply C.congr';filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uCanon uSlope;field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
#print axioms uTensor2_limit
#print axioms uCanon2_limit
#print axioms normalCanon_limit
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

