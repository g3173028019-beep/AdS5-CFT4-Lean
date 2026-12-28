import AdS5CFT4.Gauge.ShearComplexNonzero
/-! True finite canonical UV coefficient for the general complex
damped mode. Subtract exactly the local s⁻² and logarithmic terms
from the actual source polynomial. The remaining response is
β(q)+4B/A, with A the actual nonzero global source and B the actual
independent normalizable matching coefficient. This is not a fitted
Green function. Its holomorphic dependence is a separate theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (extn)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def counterC (q:ℂ) (s:ℝ):ℂ:=2*alphaC q/(s:ℂ)^2+4*betaC q*(Real.log s:ℂ)
def sourceCanonC (q:ℂ) (s:ℝ):ℂ:=(black s:ℂ)/(s:ℂ)^3*sourceCD q s
theorem sourceCanon_exact (q:ℂ) {s:ℝ} (h:0<s):
    sourceCanonC q s-counterC q s=betaC q-2*alphaC q*(s:ℂ)^2-betaC q*(s:ℂ)^4-
      4*betaC q*((s:ℂ)^3*(rlog s:ℂ)):=by
  unfold sourceCanonC counterC sourceCD black rlog;push_cast;field_simp [ofReal_ne_zero.mpr h.ne'];ring
theorem sourceCanon_limit (q:ℂ):Tendsto (fun s=>sourceCanonC q s-counterC q s) (𝓝[>] (0:ℝ)) (𝓝 (betaC q)):=by
  have R:Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun s:ℝ=>(rlog s:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have D:Continuous (fun s:ℝ=>(rlog s:ℂ)):=Complex.continuous_ofReal.comp rlog_cont
    simpa only [rlog,zero_mul,Complex.ofReal_zero] using (D.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have C:=(((R.pow 2).const_mul (2*alphaC q)).const_sub (betaC q)).sub ((R.pow 4).const_mul (betaC q)) |>.sub (((R.pow 3).mul L).const_mul (4*betaC q))
  simp only [zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),mul_zero,zero_mul,sub_zero] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with s (p:0<s)
  exact (sourceCanon_exact q p).symm
theorem uvCanon_sub_source {q:ℂ} {B:Band} {src vev:ℂ} {V:X} (D:Law 4 (uvDataC q B src vev) V):
    Tendsto (fun u=>uCanonC q B src V u-src*sourceCanonC q (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (4*vev)):=by
  obtain ⟨N,Z⟩:=remainder_limitC D
  have C:=(black_limit B).mul ((N.const_mul 4).add (((us_limit B).mul Z).div_const (B.a:ℂ)))
  simp only [mul_zero,zero_div,one_mul,add_zero] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with u (p:0<u)
  unfold uCanonC uSlopeC sourceCanonC
  field_simp [ofReal_ne_zero.mpr (us_pos B p).ne',ofReal_ne_zero.mpr (band_a_pos B).ne'] <;>ring
theorem us_ratio_filter (B:Band):Tendsto (us B) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · unfold us;simpa using t.const_mul B.a
  · filter_upwards [self_mem_nhdsWithin] with u (p:0<u);exact us_pos B p
theorem uvCanon_finite {q:ℂ} {B:Band} {src vev:ℂ} {V:X} (D:Law 4 (uvDataC q B src vev) V):
    Tendsto (fun u=>uCanonC q B src V u-src*counterC q (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (src*betaC q+4*vev)):=by
  have A:=(sourceCanon_limit q).comp (us_ratio_filter B) |>.const_mul src
  have C:=A.add (uvCanon_sub_source D)
  apply C.congr'
  filter_upwards with u
  change src*(sourceCanonC q (us B u)-counterC q (us B u))+(uCanonC q B src V u-src*sourceCanonC q (us B u))=_
  ring
theorem boundaryCanon_finite {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):
    Tendsto (fun u=>(boundaryPairC M u).2-M.a*counterC q (us (cBand q h) u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC q+4*M.b)):=by
  have A:=(uvCanon_finite M.lawS).const_mul M.a
  have B:=(uvCanon_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold boundaryPairC uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem complex_finite_response {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):
    Tendsto (fun s=>(normalizedC M s).2-counterC q s) (𝓝[>] (0:ℝ)) (𝓝 (betaC q+4*M.b/M.a)):=by
  have E:=((boundaryCanon_finite M).comp (uv_ratio_filter (cBand q h))).const_mul M.a⁻¹
  have n:=complex_source_ne M
  have e:M.a⁻¹*(M.a*betaC q+4*M.b)=betaC q+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (cBand q h)))] with s (p:0<s) t
  have r:us (cBand q h) (s/(cBand q h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold normalizedC globalFieldC uvChartC;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
#print axioms complex_finite_response
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

