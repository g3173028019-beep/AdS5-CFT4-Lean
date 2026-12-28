import AdS5CFT4.Gauge.ShearEuclReality
/-! Actual source-normalized thermal Euclidean tensor is positive,
strictly decreasing, and has strictly negative canonical current at
every interior radius. No nodes occur at positive Euclidean momenta. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open scoped Topology ComplexConjugate
def realField {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (s:ℝ):ℝ:=(normalizedE M s).1.re
def realCurrent {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (s:ℝ):ℝ:=(normalizedE M s).2.re
theorem realField_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    HasDerivAt (realField M) (s^3/black s*realCurrent M s) s:=by
  have F:HasDerivAt (fun t=>(normalizedE M t).1) (physicalVectorE Q s (normalizedE M s)).1 s:=by simpa using (normalizedE_row M p).hasFDerivAt.fst.hasDerivAt
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s F).congr_deriv
  have k:((s:ℂ)^3/(black s:ℂ))=(s^3/black s:ℝ):=by push_cast;rfl
  unfold physicalVectorE realCurrent
  rw [k];simp only [Prod.fst,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
theorem realCurrent_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    HasDerivAt (realCurrent M) (Q^2/(black s*s^3)*realField M s) s:=by
  have F:HasDerivAt (fun t=>(normalizedE M t).2) (physicalVectorE Q s (normalizedE M s)).2 s:=by simpa using (normalizedE_row M p).hasFDerivAt.snd.hasDerivAt
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s F).congr_deriv
  have k:((Q:ℂ)^2/((black s:ℂ)*(s:ℂ)^3))=(Q^2/(black s*s^3):ℝ):=by push_cast;rfl
  unfold physicalVectorE realField
  rw [k];simp only [Prod.snd,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
theorem work_nonpos {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    realField M s*realCurrent M s≤0:=by
  have D:=normalized_dirichlet M
  have mon:=arbitrary_work_mono h D.equation
  have A:=(continuous_conj.continuousAt.tendsto.comp D.fieldIR).mul D.currentIR
  simp only [map_zero,zero_mul] at A
  have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (continuous_re.continuousAt (x:=(0:ℂ))).tendsto
  have L:Tendsto (fun s=>workE (normalizedE M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp A
  have P:workE (normalizedE M s)≤0:=by
    apply ge_of_tendsto L
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds p.2)] with t ht q
    exact mon p ⟨p.1.trans q,ht⟩ q.le
  unfold workE at P
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,(actual_real M p).1,(actual_real M p).2] at P
  exact P
theorem square_antitone {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):AntitoneOn (fun s=>(realField M s)^2) exterior:=by
  have D (s:ℝ) (p:s∈exterior):HasDerivAt (fun t=>(realField M t)^2) (2*realField M s*(s^3/black s*realCurrent M s)) s:=by
    apply ((realField_d M p).pow 2).congr_deriv;norm_num <;>ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun s p=>(D s p).continuousAt.continuousWithinAt)
  · intro s p;rw [isOpen_Ioo.interior_eq] at p;exact (D s p).differentiableAt.differentiableWithinAt
  · intro s p;rw [isOpen_Ioo.interior_eq] at p;rw [(D s p).deriv]
    have E:0<s^3/black s:=div_pos (pow_pos p.1 _) (bpos ⟨p.1.le,p.2⟩)
    calc _=2*(s^3/black s)*(realField M s*realCurrent M s):=by ring
      _≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (work_nonpos M p)
theorem normalized_envelope {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun s=>(Real.exp (Q*T s):ℂ)*(normalizedE M s).1) (𝓝[<] (1:ℝ)) (𝓝 M.a⁻¹):=by
  have E:=(scaled_horizon_field h M).const_mul M.a⁻¹;simp only [mul_one] at E
  apply E.congr;intro s;unfold normalizedE;change _=(Real.exp (Q*T s):ℂ)*(M.a⁻¹*(globalFieldE M s).1);ring
theorem no_node {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):realField M s≠0:=by
  intro z
  have K:∀ᶠ t in 𝓝[<] (1:ℝ),(Real.exp (Q*T t):ℂ)*(normalizedE M t).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds p.2)] with t ht q
    have r:t∈exterior:=⟨p.1.trans q,ht⟩
    have E:realField M t^2≤0:=by simpa only [z,zero_pow (by decide:2≠0)] using (square_antitone M) p r q.le
    have F:realField M t=0:=by nlinarith
    have J:(normalizedE M t).1=0:=Complex.ext F (actual_real M r).1
    rw [J,mul_zero]
  have E:=tendsto_nhds_unique ((normalized_envelope M).congr' K) tendsto_const_nhds
  exact (inv_ne_zero (euclidean_source_ne M)) E
theorem positive_field {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):0<realField M s:=by
  have R:Tendsto (realField M) (𝓝[>] (0:ℝ)) (𝓝 1):=continuous_re.continuousAt.tendsto.comp (normalizedE_source M)
  have P:∀ᶠ t in 𝓝[>] (0:ℝ),0<realField M t:=R.eventually (Ioi_mem_nhds zero_lt_one)
  have A:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi (0:ℝ) ∧ t∈Iio s:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds p.1)] with t a b
    exact ⟨a,b⟩
  obtain ⟨t,⟨⟨ht,hs⟩,hf⟩⟩:=(A.and P).exists
  change 0<t at ht
  change t<s at hs
  by_contra! neg
  have C:ContinuousOn (realField M) (Icc t s):=fun x hx=>(realField_d M ⟨ht.trans_le hx.1,hx.2.trans_lt p.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩:=intermediate_value_Icc' hs.le C (show (0:ℝ)∈Icc (realField M s) (realField M t) from ⟨neg,hf.le⟩)
  exact no_node M ⟨ht.trans_le hx.1,hx.2.trans_lt p.2⟩ e
theorem current_nonpos {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    realCurrent M s≤0:=by
  by_contra! e
  exact (not_lt_of_ge (work_nonpos M p)) (mul_pos (positive_field M p) e)
theorem current_strict {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    StrictMonoOn (realCurrent M) exterior:=by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s p=>(realCurrent_d M p).continuousAt.continuousWithinAt)
  intro s p;rw [isOpen_Ioo.interior_eq] at p;rw [(realCurrent_d M p).deriv]
  exact mul_pos (div_pos (pow_pos h _) (mul_pos (bpos ⟨p.1.le,p.2⟩) (pow_pos p.1 _))) (positive_field M p)
theorem current_negative {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    realCurrent M s<0:=by
  let t:ℝ:=(s+1)/2
  have l:s<t:=by dsimp [t];linarith [p.2]
  have r:t∈exterior:=⟨p.1.trans l,by dsimp [t];linarith [p.2]⟩
  exact ((current_strict M) p r l).trans_le (current_nonpos M r)
theorem field_strict_decreasing {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    StrictAntiOn (realField M) exterior:=by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun s p=>(realField_d M p).continuousAt.continuousWithinAt)
  intro s p;rw [isOpen_Ioo.interior_eq] at p;rw [(realField_d M p).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (pow_pos p.1 _) (bpos ⟨p.1.le,p.2⟩)) (current_negative M p)
#print axioms positive_field
#print axioms field_strict_decreasing
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

