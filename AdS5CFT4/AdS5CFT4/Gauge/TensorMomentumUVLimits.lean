import AdS5CFT4.Gauge.TensorMomentumUVEquation
/-! Actual independent UV source and normalizable asymptotics for
the nonzero-spatial-momentum Euler state. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
attribute [local irreducible] uvDataK sourceC sourceCD extn
theorem remainder_limitK {ω:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B src vev) V):
    Tendsto (extn V.1) (𝓝[>] (0:ℝ)) (𝓝 vev) ∧ Tendsto (extn V.2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have a:=uv_tipK L
  have N:extn V.1 0=vev:=(ext_val _ zero).trans a.1
  have Z:extn V.2 0=0:=(ext_val _ zero).trans a.2
  exact ⟨by simpa only [N] using ((ext_cont V.1).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),
    by simpa only [Z] using ((ext_cont V.2).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))⟩
theorem uTensorK2_limit {ω:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B src vev) V):
    Tendsto (fun x=>(uTensorC ω B src V x-src)/(us B x:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (src*(alphaC ω))):=by
  have A:=us_limit B;have R:=rlog_limit B
  have N:=(remainder_limitK L).1
  have C:=((((A.mul R).const_mul (betaC ω)).const_add (alphaC ω)).const_mul src).add ((A.pow 2).mul N)
  simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide:2≠0)] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uTensorC sourceC;push_cast
  field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne'] <;>ring
theorem uCanonK2_limit {ω:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B src vev) V):
    Tendsto (fun x=>(us B x:ℂ)^2*uCanonC ω B src V x) (𝓝[>] (0:ℝ)) (𝓝 (2*alphaC ω*src)):=by
  have A:=us_limit B;have R:=rlog_limit B;have F:=black_limit B
  obtain ⟨N,Z⟩:=remainder_limitK L
  have C:=F.mul (((((A.mul ((R.const_mul 4).add A)).const_mul (betaC ω)).const_add (2*alphaC ω)).const_mul src).add
      (((A.pow 2).mul N).const_mul 4) |>.add (((A.pow 3).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_div,one_mul] at C
  have D:Tendsto (fun x=>(black (us B x):ℂ)*(src*(2*alphaC ω+betaC ω*(us B x:ℂ)*(4*(rlog (us B x):ℂ)+(us B x:ℂ)))+4*(us B x:ℂ)^2*extn V.1 x+(us B x:ℂ)^3*extn V.2 x/(B.a:ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 (2*alphaC ω*src)):=by convert C using 1 <;>first | (funext x;ring) | ring
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uCanonC uSlopeC sourceCD;push_cast
  field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem normal4_limitK {ω:ℂ} {k:ℝ} {B:Band} {vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B 0 vev) V):
    Tendsto (fun x=>uTensorC ω B 0 V x/(us B x:ℂ)^4) (𝓝[>] (0:ℝ)) (𝓝 vev):=by
  apply (remainder_limitK L).1.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uTensorC;simp only [zero_mul,zero_add];field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne']
theorem normalCanon_limitK {ω:ℂ} {k:ℝ} {B:Band} {vev:ℂ} {V:X} (L:Law 4 (uvDataK ω k B 0 vev) V):
    Tendsto (uCanonC ω B 0 V) (𝓝[>] (0:ℝ)) (𝓝 (4*vev)):=by
  obtain ⟨N,Z⟩:=remainder_limitK L
  have C:=(black_limit B).mul ((N.const_mul 4).add (((us_limit B).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_div,one_mul,add_zero] at C
  apply C.congr';filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold uCanonC uSlopeC;field_simp [ofReal_ne_zero.mpr (us_pos B hx).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
#print axioms uTensorK2_limit
#print axioms normalCanon_limitK
end AdS5CFT4.Gauge.TensorMomentum
