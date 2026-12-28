import AdS5CFT4.Gauge.TensorMomentumGlobal
import AdS5CFT4.Gauge.ShearComplexRenormalized
/-! True finite canonical nonzero-k response. The subtraction is the
vacuum effective squared momentum polynomial and logarithm, but the
actual normalizable/source matching ratio uses the distinct thermal
nonzero-spatial-momentum equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
theorem uvCanonK_sub_source {q:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (D:Law 4 (uvDataK q k B src vev) V):
    Tendsto (fun u=>uCanonC q B src V u-src*sourceCanonC q (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (4*vev)):=by
  obtain ⟨N,Z⟩:=remainder_limitK D
  have C:=(black_limit B).mul ((N.const_mul 4).add (((us_limit B).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_div,one_mul,add_zero] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with u (p:0<u)
  unfold uCanonC uSlopeC sourceCanonC
  field_simp [ofReal_ne_zero.mpr (us_pos B p).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem uvCanonK_finite {q:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (D:Law 4 (uvDataK q k B src vev) V):
    Tendsto (fun u=>uCanonC q B src V u-src*counterC q (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (src*betaC q+4*vev)):=by
  have A:=(sourceCanon_limit q).comp (us_ratio_filter B) |>.const_mul src
  have C:=A.add (uvCanonK_sub_source D)
  apply C.congr'
  filter_upwards with u
  change src*(sourceCanonC q (us B u)-counterC q (us B u))+(uCanonC q B src V u-src*sourceCanonC q (us B u))=_
  ring
theorem kBoundaryCanon_finite {q:ℂ} {h:0<q.re} {k:ℝ} (M:KMatching k q h):
    Tendsto (fun u=>(kBoundaryPair M u).2-M.a*counterC M.e (us (narrowK k q h) u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC M.e+4*M.b)):=by
  have A:=(uvCanonK_finite M.lawS).const_mul M.a
  have B:=(uvCanonK_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold kBoundaryPair uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem k_finite_response {q:ℂ} {h:0<q.re} {k:ℝ} (M:KMatching k q h):
    Tendsto (fun s=>(kNormalized M s).2-counterC M.e s) (𝓝[>] (0:ℝ)) (𝓝 (betaC M.e+4*M.b/M.a)):=by
  have E:=((kBoundaryCanon_finite M).comp (uv_ratio_filter (narrowK k q h))).const_mul M.a⁻¹
  have n:=kSource_nonzero M
  have e:M.a⁻¹*(M.a*betaC M.e+4*M.b)=betaC M.e+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowK k q h)))] with s (p:0<s) t
  have r:us (narrowK k q h) (s/(narrowK k q h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold kNormalized kGlobal kUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
#print axioms k_finite_response
end AdS5CFT4.Gauge.TensorMomentum
