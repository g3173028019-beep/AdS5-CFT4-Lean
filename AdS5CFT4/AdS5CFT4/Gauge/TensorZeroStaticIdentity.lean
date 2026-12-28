import AdS5CFT4.Gauge.TensorZeroDynamicMatch
/-! The actual static limit is identified with the separately
constructed finite-p source-normalized Volterra solution for k²≤1.
This makes the previously computed curvature coefficient the genuine
static-frequency limit of the dynamical retarded response. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology ComplexConjugate
theorem zeroNorm_source2 {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun s:ℝ=>((zeroNormalized M s).1-1)/(s:ℂ)^2) (𝓝[>] 0) (𝓝 (alphaC (k:ℂ))):=by
  have n:=zeroSource_ne M
  have F:=((zeroBoundary_source2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*alphaC (k:ℂ))=alphaC (k:ℂ):=by field_simp [n]
  rw [e] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s (p:0<s) t
  have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
  unfold zeroNormalized zeroGlobal zeroUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_fst,smul_eq_mul]
  field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
theorem zeroNorm_current2 {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun s:ℝ=>(s:ℂ)^2*(zeroNormalized M s).2) (𝓝[>] 0) (𝓝 (2*alphaC (k:ℂ))):=by
  have n:=zeroSource_ne M
  have E:=((zeroBoundary_canon2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*2*alphaC (k:ℂ))=2*alphaC (k:ℂ):=by field_simp [n]
  rw [e] at E
  apply E.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s t
  have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
  unfold zeroNormalized zeroGlobal zeroUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul];ring
theorem static_source2 {p:ℝ} (h:p∈Icc (0:ℝ) 1):
    Tendsto (fun s:ℝ=>(staticField p s-1)/(s:ℂ)^2) (𝓝[>] 0) (𝓝 (-(p:ℂ)/4)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have X:Tendsto (fun s:ℝ=>s) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have T:=X.const_mul p;simp only [mul_zero] at T
  apply squeeze_zero' _ _ T
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with s (a:0<s) b
    have E:(staticField p s-1)/(s:ℂ)^2-(-(p:ℂ)/4)=
        (staticField p s-1+(p:ℂ)*(s:ℂ)^2/4)/(s:ℂ)^2:=by field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
    rw [E,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact (div_le_div_of_nonneg_right (field_remainder_small h ⟨a.le,b.le⟩) (pow_nonneg a.le _)).trans_eq (by field_simp [a.ne'] <;>ring)
theorem static_current2 {p:ℝ} (h:p∈Icc (0:ℝ) 1):
    Tendsto (fun s:ℝ=>(s:ℂ)^2*staticCurrent p s) (𝓝[>] 0) (𝓝 (-(p:ℂ)/2)):=by
  have A:Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    change Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ))
    have X:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
    rw [Complex.ofReal_zero] at X
    exact X.mono_left nhdsWithin_le_nhds
  have Q:= (A.pow 2).mul (actual_static_finite h)
  simp only [zero_pow (by norm_num:2≠0),zero_mul] at Q
  have B:Tendsto (fun s:ℝ=>(rlog s:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have C:Tendsto rlog (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [rlog] using rlog_cont.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (Complex.ofReal ∘ rlog) _ _
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp C
  have P:=(A.mul B).const_mul ((p:ℂ)^2/4)
  simp only [zero_mul,mul_zero] at P
  have R:=(Q.sub P).sub_const ((p:ℂ)/2)
  simp only [sub_self,zero_sub] at R
  rw [show -(p:ℂ)/2=-((p:ℂ)/2) by ring]
  apply R.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs:0<s)
  unfold staticSubtracted rlog
  change (s:ℂ)^2*(staticCurrent p s+(p:ℂ)/(2*(s:ℂ)^2)+(p:ℂ)^2*(Real.log s:ℂ)/4)-((p:ℂ)^2/4)*((s:ℂ)*(s*Real.log s:ℝ))-(p:ℂ)/2=_
  push_cast;field_simp [ofReal_ne_zero.mpr hs.ne'] <;>ring
theorem zero_matches_static {k:ℝ} {B:Band} (M:ZeroMatch k B) (h:k^2≤1):
    ∀s∈exterior,zeroNormalized M s=staticPair (k^2) s:=by
  let p:=k^2
  have hp:p∈Icc (0:ℝ) 1:=⟨sq_nonneg _,h⟩
  let W:=fun s:ℝ=>zeroNormalized M s-staticPair p s
  have D:=canonicalK_sub (zeroNormalized_row M) (actual_static_solves k h)
  have a:alphaC (k:ℂ)=-(p:ℂ)/4:=by unfold alphaC p;push_cast;rfl
  have F: Tendsto (fun s:ℝ=>(W s).1/(s:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    have A:=(zeroNorm_source2 M).sub (static_source2 hp)
    rw [a,sub_self] at A
    apply A.congr;intro s;unfold W staticPair;simp only [Pi.sub_apply,Prod.fst_sub,Prod.fst];ring
  have J: Tendsto (fun s:ℝ=>(s:ℂ)^2*(W s).2) (𝓝[>] 0) (𝓝 0):=by
    have A:=(zeroNorm_current2 M).sub (static_current2 hp)
    rw [a,show 2*(-(p:ℂ)/4)= -(p:ℂ)/2 by ring,sub_self] at A
    apply A.congr;intro s;unfold W staticPair;simp only [Pi.sub_apply,Prod.snd_sub,Prod.snd];ring
  have UV:Tendsto (fun s=>workC (W s)) (𝓝[>] 0) (𝓝 0):=by
    have A:=(continuous_conj.continuousAt.tendsto.comp F).mul J;simp only [map_zero,zero_mul] at A
    apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with s (h:0<s)
    unfold workC;simp only [Function.comp_apply,map_div₀,map_pow,Complex.conj_ofReal]
    field_simp [ofReal_ne_zero.mpr h.ne']
  have hs:Tendsto (staticField p) (𝓝[<] (1:ℝ)) (𝓝 (staticField p 1)):=
    ((ext_cont _).continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have A:Tendsto (fun s=>(zeroNormalized M s).1) (𝓝[<] (1:ℝ)) (𝓝 M.a⁻¹):=by
    have V:=((continuous_fst.tendsto _).comp (zeroGlobal_horizon M)).const_mul M.a⁻¹
    simpa [zeroNormalized] using V
  have J0:Tendsto (fun s=>(zeroNormalized M s).2) (𝓝[<] (1:ℝ)) (𝓝 (0:ℂ)):=by
    have V:=((continuous_snd.tendsto _).comp (zeroGlobal_horizon M)).const_mul M.a⁻¹
    simpa [zeroNormalized] using V
  have F0:Tendsto (fun s=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 (M.a⁻¹-staticField p 1)):=A.sub hs
  have D0:Tendsto (fun s=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    change Tendsto (fun s=>(zeroNormalized M s).2-staticCurrent p s) _ _
    simpa only [sub_zero] using J0.sub (static_current_horizon p)
  have IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    unfold workC
    simpa only [mul_zero,Function.comp_def] using ((continuous_conj.continuousAt.tendsto.comp F0).mul D0)
  have src:Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    change Tendsto (fun s=>(zeroNormalized M s).1-staticField p s) _ _
    simpa only [sub_self] using (zeroNormalized_source M).sub (static_source hp)
  intro s hs
  exact sub_eq_zero.mp (static_no_source D UV IR src s hs)
theorem zero_response_static {k:ℝ} {B:Band} (M:ZeroMatch k B) (h:k^2≤1):
    betaC (k:ℂ)+4*M.b/M.a=staticResponse (k^2):=by
  have A:=zero_finite_response M
  have B0:=actual_static_finite (p:=k^2) ⟨sq_nonneg _,h⟩
  have E:=zero_matches_static M h
  apply tendsto_nhds_unique A
  apply B0.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s (p:0<s) q
  rw [E s ⟨p,q⟩];unfold staticPair
  exact static_counter_exact (e:=(k:ℂ)) (p:=k^2) (by push_cast;rfl) s
theorem actual_qzero_static {k:ℝ} (h:k^2≤1):
    Tendsto (actualKResponse k) (𝓝[{q:ℂ|0<q.re}] (0:ℂ)) (𝓝 (staticResponse (k^2))):=by
  obtain ⟨M,A⟩:=actual_zero_dynamic_match k
  rwa [zero_response_static M h] at A
#print axioms actual_qzero_static
end AdS5CFT4.Gauge.TensorMomentum.Static
