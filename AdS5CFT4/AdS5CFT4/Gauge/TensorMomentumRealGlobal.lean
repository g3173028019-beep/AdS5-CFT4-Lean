import AdS5CFT4.Gauge.TensorMomentumRealMatching
import AdS5CFT4.Gauge.TensorMomentumGlobal
/-! Actual finite-real-frequency original tensor solution at every
real spatial momentum. A conserved physical optical flux proves the
nonvanishing of its UV source. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology ComplexConjugate
def rkGlobal {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h) (s:ℝ):UP:=
    if s≤(narrowRealK k ω h).a then rkUVChart M s else rkHorChart k ω h s
theorem rkGlobal_cont {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):ContinuousOn (rkGlobal M) exterior:=by
  let a:ℝ:=(narrowRealK k ω h).a
  change ContinuousOn ((Iic a).piecewise (rkUVChart M) (rkHorChart k ω h)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact rkMeet M
  · intro s hs;exact (rkUVChart_contAt M hs.1.1).continuousWithinAt
  · apply (rkHorChart_cont k ω h).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem rkGlobal_row {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):Solves (-I*(ω:ℂ)) k (rkGlobal M):=by
  let a:ℝ:=(narrowRealK k ω h).a
  let W:=rkGlobal M
  let g:=fun s=>canonicalRow (-I*(ω:ℂ)) k s (W s)
  have C:=rkGlobal_cont M
  have G:=kPhysical_cont (q:=-I*(ω:ℂ)) (k:=k) C
  have hm:a∈exterior:=⟨band_a_pos _,(narrowRealK k ω h).ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=rkUVChart M s:=if_pos hs.2.le
    change HasDerivAt W (canonicalRow (-I*(ω:ℂ)) k s (W s)) s
    rw [e]
    apply (rkUVChart_row M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=rkHorChart k ω h s:=if_neg hs.1.not_ge
    change HasDerivAt W (canonicalRow (-I*(ω:ℂ)) k s (W s)) s
    rw [e]
    apply (rkHorChart_d k h hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem rkGlobal_source {k:ℝ} {ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun s=>(rkGlobal M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((rkBoundary_source M).comp (uv_ratio_filter (narrowRealK k ω h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowRealK k ω h)))] with s p
  unfold rkGlobal;rw [if_pos p.le];rfl
theorem real_q_sq (ω:ℝ):(-I*(ω:ℂ))^2=(-(ω^2):ℝ):=by
  calc (-I*(ω:ℂ))^2=I^2*(ω:ℂ)^2:=by ring
    _=_:=by rw [I_sq];push_cast;ring
theorem real_canonical_flux_d {k ω:ℝ} {W:ℝ→UP} (D:Solves (-I*(ω:ℂ)) k W) {s:ℝ} (p:s∈exterior):
    HasDerivAt (fun t=>(workC (W t)).im) 0 s:=by
  apply (imCLM.hasFDerivAt.comp_hasDerivAt s (actual_complex_work D p)).congr_deriv
  rw [real_q_sq]
  simp [←Complex.ofReal_div,←Complex.ofReal_pow,←Complex.ofReal_add,←Complex.ofReal_mul]
theorem rkGlobal_flux {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h) {s:ℝ} (p:s∈exterior):
    (workC (rkGlobal M s)).im=ω:=by
  let B:=narrowRealK k ω h
  have a:B.a∈exterior:=⟨band_a_pos B,B.ahi⟩
  have E:(workC (rkGlobal M B.a)).im=ω:=by
    unfold rkGlobal;rw [if_pos le_rfl,rkMeet]
    unfold rkHorChart
    rw [sub_self,zero_div]
    exact rkCanonical_flux k h (by norm_num)
  have D (x:ℝ) (p:x∈exterior):HasDerivAt (fun t=>(workC (rkGlobal M t)).im) 0 x:=real_canonical_flux_d (rkGlobal_row M) p
  have W:=isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx=>(D x hx).differentiableAt.differentiableWithinAt) (differentiableOn_const (c:=ω))
    (fun x hx=>by rw [(D x hx).deriv,deriv_const]) a E
  exact W p
theorem rkSource_ne {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):M.a≠0:=by
  intro z
  have C:Tendsto (fun u=>(rkBoundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitK M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold rkBoundaryPair;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(rkGlobal M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter (narrowRealK k ω h))).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowRealK k ω h)))] with s p
    unfold rkGlobal;rw [if_pos p.le];rfl
  have F:=rkGlobal_source M;rw [z] at F
  have UV:Tendsto (fun s=>workC (rkGlobal M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  have R:Tendsto (fun s=>(workC (rkGlobal M s)).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Tendsto (fun z:ℂ=>z.im) (𝓝 (0:ℂ)) (𝓝 (0:ℝ)):=by
      simpa only [Complex.zero_im] using (Complex.continuous_im.continuousAt (x:=(0:ℂ))).tendsto
    exact C.comp UV
  have E:∀ᶠ s in 𝓝[>] (0:ℝ),(workC (rkGlobal M s)).im=ω:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s lo hi
    exact rkGlobal_flux M ⟨lo,hi⟩
  exact h.ne' (tendsto_nhds_unique (R.congr' E) tendsto_const_nhds).symm
def rkNormalized {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h) (s:ℝ):UP:=M.a⁻¹•rkGlobal M s
theorem rkNormalized_row {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Solves (-I*(ω:ℂ)) k (rkNormalized M):=by
  intro s p
  apply ((rkGlobal_row M s p).const_smul M.a⁻¹).congr_deriv
  unfold rkNormalized canonicalRow
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem rkNormalized_flux {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h) {s:ℝ} (p:s∈exterior):
    (workC (rkNormalized M s)).im=ω/‖M.a‖^2:=by
  have m:=rkGlobal_flux M p
  have E:workC (rkNormalized M s)=(‖M.a⁻¹‖^2:ℝ)*workC (rkGlobal M s):=by
    unfold rkNormalized workC
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
    have A:conj M.a⁻¹*M.a⁻¹=(‖M.a⁻¹‖^2:ℝ):=by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [←A];ring
  rw [E,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,m,norm_inv]
  ring
#print axioms rkGlobal_row
#print axioms rkSource_ne
#print axioms rkNormalized_flux
end AdS5CFT4.Gauge.TensorMomentum
