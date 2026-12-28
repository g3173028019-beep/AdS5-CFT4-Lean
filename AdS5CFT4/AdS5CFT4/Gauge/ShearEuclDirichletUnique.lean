import AdS5CFT4.Gauge.ShearEuclOpticalTips
/-! The actual Euclidean boundary-value problem is unique under the
physical regular endpoint conditions. This is stronger than uniqueness
of the chosen local Volterra fixed point. In particular, conjugation
preserves the specified real source and regular conditions. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open scoped Topology ComplexConjugate
def SolvesE (Q:ℝ) (W:ℝ→UP):Prop:=∀s∈exterior,HasDerivAt W (physicalVectorE Q s (W s)) s
theorem arbitrary_work_d {Q:ℝ} {W:ℝ→UP} (D:SolvesE Q W) {s:ℝ} (hs:s∈exterior):
    HasDerivAt (fun t=>workE (W t)) (workDensityE Q s (W s)) s:=by
  have V:=D s hs
  have F:HasDerivAt (fun t=>(W t).1) (physicalVectorE Q s (W s)).1 s:=by simpa using V.hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(W t).2) (physicalVectorE Q s (W s)).2 s:=by simpa using V.hasFDerivAt.snd.hasDerivAt
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s (C.mul J)).congr_deriv
  have k:((s:ℂ)^3/(black s:ℂ))=(s^3/black s:ℝ):=by push_cast;rfl
  have c:((Q:ℂ)^2/((black s:ℂ)*(s:ℂ)^3))=(Q^2/(black s*s^3):ℝ):=by push_cast;rfl
  unfold workDensityE physicalVectorE;rw [k,c]
  simp [absSq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,sub_zero]
  ring
theorem arbitrary_work_mono {Q:ℝ} (h:0<Q) {W:ℝ→UP} (D:SolvesE Q W):
    MonotoneOn (fun s=>workE (W s)) exterior:=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s hs=>(arbitrary_work_d D hs).continuousAt.continuousWithinAt)
  · intro s hs;rw [isOpen_Ioo.interior_eq] at hs;exact (arbitrary_work_d D hs).differentiableAt.differentiableWithinAt
  · intro s hs;rw [isOpen_Ioo.interior_eq] at hs;rw [(arbitrary_work_d D hs).deriv];exact (workDensity_pos h hs _).1
theorem unique_zero_work {Q:ℝ} (h:0<Q) {W:ℝ→UP} (D:SolvesE Q W)
    (UV:Tendsto (fun s=>workE (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workE (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  have mon:=arbitrary_work_mono h D
  have w0 (s:ℝ) (hs:s∈exterior):workE (W s)=0:=by
    apply le_antisymm
    · apply ge_of_tendsto IR
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hs.2)] with t ht ht'
      exact mon hs ⟨hs.1.trans ht',ht⟩ ht'.le
    · apply le_of_tendsto UV
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with t ht ht'
      exact mon ⟨ht,ht'.trans hs.2⟩ hs ht'.le
  have zeroF (s:ℝ) (hs:s∈exterior):(W s).1=0:=by
    have E:HasDerivAt (fun t=>workE (W t)) 0 s:=by
      apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht;exact w0 t ht
    exact (workDensity_pos h hs _).2 ((arbitrary_work_d D hs).unique E)
  intro s hs
  have F:HasDerivAt (fun t=>(W t).1) (physicalVectorE Q s (W s)).1 s:=by simpa using (D s hs).hasFDerivAt.fst.hasDerivAt
  have E:HasDerivAt (fun t=>(W t).1) 0 s:=by
    apply (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht;exact zeroF t ht
  have N:((s:ℂ)^3/(black s:ℂ))≠0:=div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hs.1.ne')) (ofReal_ne_zero.mpr (bpos ⟨hs.1.le,hs.2⟩).ne')
  have Z:(s:ℂ)^3/(black s:ℂ)*(W s).2=0:=F.unique E
  exact Prod.ext (zeroF s hs) ((mul_eq_zero.mp Z).resolve_left N)
structure DirichletE (Q:ℝ) (W:ℝ→UP):Prop where
  equation : SolvesE Q W
  source2 : Tendsto (fun s:ℝ=>((W s).1-1)/(s:ℂ)^2) (𝓝[>] 0) (𝓝 (-(alpha Q:ℂ)))
  current2 : Tendsto (fun s:ℝ=>(s:ℂ)^2*(W s).2) (𝓝[>] 0) (𝓝 (-2*(alpha Q:ℂ)))
  fieldIR : Tendsto (fun s=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 0)
  currentIR : Tendsto (fun s=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0)
theorem normalized_dirichlet {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):DirichletE Q (normalizedE M):=by
  obtain ⟨A,B⟩:=horizon_decay h M
  refine ⟨fun s hs=>normalizedE_row M hs,normalizedE_source2 M,normalizedE_current2 M,?_,?_⟩
  · have C:=A.const_mul M.a⁻¹;simp only [mul_zero] at C;exact C
  · have C:=B.const_mul M.a⁻¹;simp only [mul_zero] at C;exact C
theorem dirichlet_unique {Q:ℝ} (h:0<Q) {W Z:ℝ→UP} (A:DirichletE Q W) (B:DirichletE Q Z):
    EqOn W Z exterior:=by
  let K:=fun s=>W s-Z s
  have D:SolvesE Q K:=by
    intro s hs;apply ((A.equation s hs).sub (B.equation s hs)).congr_deriv
    unfold physicalVectorE K
    ext1 <;>simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] <;>ring
  have U:Tendsto (fun s:ℝ=>(K s).1/(s:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    have C:=A.source2.sub B.source2;simp only [sub_self] at C
    apply C.congr;intro s;unfold K;simp only [Prod.fst_sub];ring
  have V:Tendsto (fun s:ℝ=>(s:ℂ)^2*(K s).2) (𝓝[>] 0) (𝓝 0):=by
    have C:=A.current2.sub B.current2;simp only [sub_self] at C
    apply C.congr;intro s;unfold K;simp only [Prod.snd_sub];ring
  have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (continuous_re.continuousAt (x:=(0:ℂ))).tendsto
  have UV:Tendsto (fun s=>workE (K s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:=((continuous_conj.continuousAt.tendsto.comp U).mul V);simp only [map_zero,zero_mul] at C
    apply (R.comp C).congr'
    filter_upwards [self_mem_nhdsWithin] with s (p:0<s)
    change (conj ((K s).1/(s:ℂ)^2)*((s:ℂ)^2*(K s).2)).re=workE (K s)
    rw [map_div₀,map_pow,Complex.conj_ofReal]
    unfold workE;congr 1;field_simp [ofReal_ne_zero.mpr p.ne']
  have F:=A.fieldIR.sub B.fieldIR;have G:=A.currentIR.sub B.currentIR
  simp only [sub_zero] at F G
  have IR:Tendsto (fun s=>workE (K s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have C:=((continuous_conj.continuousAt.tendsto.comp F).mul G)
    simp only [map_zero,zero_mul] at C
    exact R.comp C
  intro s hs
  exact sub_eq_zero.mp (unique_zero_work h D UV IR s hs)
#print axioms dirichlet_unique
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

