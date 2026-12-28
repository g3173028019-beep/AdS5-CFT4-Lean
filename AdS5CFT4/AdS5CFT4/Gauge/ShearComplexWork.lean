import AdS5CFT4.Gauge.ShearEuclDirichletUnique
/-! Positive or signed-imaginary canonical work excludes source-free
complex damped solutions directly in the original Einstein tensor
variables. When q is real, the positive Euclidean proof applies;
when Im q≠0, multiplying the imaginary radial work by Im q makes its
derivative positive since Re q>0. No integration of singular endpoint
terms or analyticity is presumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open scoped Topology ComplexConjugate
def complexCanonicalRow (q:ℂ) (s:ℝ) (W:UP):UP:=
  ((s:ℂ)^3/(black s:ℂ)*W.2,q^2/((black s:ℂ)*(s:ℂ)^3)*W.1)
def SolvesC (q:ℂ) (W:ℝ→UP):Prop:=∀s∈exterior,HasDerivAt W (complexCanonicalRow q s (W s)) s
def workC (W:UP):ℂ:=conj W.1*W.2
def signedWork (q:ℂ) (W:UP):ℝ:=q.im*(workC W).im
theorem workC_d {q:ℂ} {W:ℝ→UP} (D:SolvesC q W) {s:ℝ} (p:s∈exterior):
    HasDerivAt (fun t=>workC (W t))
      ((s^3/black s:ℝ)*(Euclidean.absSq (W s).2:ℂ)+q^2/((black s:ℂ)*(s:ℂ)^3)*(Euclidean.absSq (W s).1:ℂ)) s:=by
  have V:=D s p
  have F:HasDerivAt (fun t=>(W t).1) (complexCanonicalRow q s (W s)).1 s:=by simpa using V.hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(W t).2) (complexCanonicalRow q s (W s)).2 s:=by simpa using V.hasFDerivAt.snd.hasDerivAt
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F
  apply (C.mul J).congr_deriv
  have k:((s:ℂ)^3/(black s:ℂ))=(s^3/black s:ℝ):=by push_cast;rfl
  have K(z:ℂ):conj z*z=(Euclidean.absSq z:ℂ):=by
    apply Complex.ext
    · change (conj z*z).re=Euclidean.absSq z
      simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,Euclidean.absSq] <;>ring
    · simp [Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
  unfold complexCanonicalRow;rw [k]
  change conj ((s^3/black s:ℝ)*(W s).2)*(W s).2+conj (W s).1*(q^2/((black s:ℂ)*(s:ℂ)^3)*(W s).1)=_
  rw [map_mul,Complex.conj_ofReal]
  calc _=(s^3/black s:ℝ)*(conj (W s).2*(W s).2)+(q^2/((black s:ℂ)*(s:ℂ)^3))*(conj (W s).1*(W s).1):=by ring
    _=_:=by rw [K,K]
theorem signedWork_d {q:ℂ} {W:ℝ→UP} (D:SolvesC q W) {s:ℝ} (p:s∈exterior):
    HasDerivAt (fun t=>signedWork q (W t))
      (2*q.re*q.im^2/(black s*s^3)*Euclidean.absSq (W s).1) s:=by
  apply ((imCLM.hasFDerivAt.comp_hasDerivAt s (workC_d D p)).const_mul q.im).congr_deriv
  have f:(black s*s^3)≠0:=mul_ne_zero (bpos ⟨p.1.le,p.2⟩).ne' (pow_ne_zero _ p.1.ne')
  have k:((black s:ℂ)*(s:ℂ)^3)=(black s*s^3:ℝ):=by push_cast;rfl
  rw [k]
  simp only [Complex.imCLM_apply,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.div_ofReal_im,zero_mul,mul_zero,add_zero,zero_add,pow_two]
  field_simp [f] <;>ring
theorem signed_density {q:ℂ} (h:0<q.re) {s:ℝ} (p:s∈exterior) (W:UP):
    0≤2*q.re*q.im^2/(black s*s^3)*Euclidean.absSq W.1:=by
  have f:=bpos ⟨p.1.le,p.2⟩
  exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg f.le (pow_nonneg p.1.le _))) (Euclidean.absSq_nonneg _)
theorem signedWork_mono {q:ℂ} (h:0<q.re) {W:ℝ→UP} (D:SolvesC q W):MonotoneOn (fun s=>signedWork q (W s)) exterior:=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s p=>(signedWork_d D p).continuousAt.continuousWithinAt)
  · intro s p;rw [isOpen_Ioo.interior_eq] at p;exact (signedWork_d D p).differentiableAt.differentiableWithinAt
  · intro s p;rw [isOpen_Ioo.interior_eq] at p;rw [(signedWork_d D p).deriv];exact signed_density h p _
theorem zero_work_unique {q:ℂ} (h:0<q.re) {W:ℝ→UP} (D:SolvesC q W)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  by_cases z:q.im=0
  · have Q:q=(q.re:ℂ):=Complex.ext (by simp) (by simpa using z)
    have EQ:Euclidean.SolvesE q.re W:=by
      intro s p;have A:=D s p
      rw [Q] at A;exact A
    have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (Complex.continuous_re.continuousAt (x:=(0:ℂ))).tendsto
    exact Euclidean.unique_zero_work h EQ (R.comp UV) (R.comp IR)
  · have R:Tendsto (fun z:ℂ=>q.im*z.im) (𝓝 0) (𝓝 0):=by
      simpa only [Complex.zero_im,mul_zero] using ((Complex.continuous_im.const_mul q.im).continuousAt (x:=(0:ℂ))).tendsto
    have L:Tendsto (fun s=>signedWork q (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=R.comp UV
    have H:Tendsto (fun s=>signedWork q (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp IR
    have mon:=signedWork_mono h D
    have E (s:ℝ) (p:s∈exterior):signedWork q (W s)=0:=by
      apply le_antisymm
      · apply ge_of_tendsto H
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds p.2)] with t ht q'
        exact mon p ⟨p.1.trans q',ht⟩ q'.le
      · apply le_of_tendsto L
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds p.1)] with t ht q'
        exact mon ⟨ht,q'.trans p.2⟩ p q'.le
    have field0 (s:ℝ) (p:s∈exterior):(W s).1=0:=by
      have d:HasDerivAt (fun t=>signedWork q (W t)) 0 s:=by
        apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds p.1 p.2] with t ht;exact E t ht
      have f:=bpos ⟨p.1.le,p.2⟩
      have c:0<2*q.re*q.im^2/(black s*s^3):=div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero z)) (mul_pos f (pow_pos p.1 _))
      apply Euclidean.absSq_eq_zero
      exact (mul_eq_zero.mp ((signedWork_d D p).unique d)).resolve_left c.ne'
    intro s p
    have F:HasDerivAt (fun t=>(W t).1) (complexCanonicalRow q s (W s)).1 s:=by simpa using (D s p).hasFDerivAt.fst.hasDerivAt
    have d:HasDerivAt (fun t=>(W t).1) 0 s:=by
      apply (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds p.1 p.2] with t ht;exact field0 t ht
    have nz:((s:ℂ)^3/(black s:ℂ))≠0:=div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr p.1.ne')) (ofReal_ne_zero.mpr (bpos ⟨p.1.le,p.2⟩).ne')
    have J:((s:ℂ)^3/(black s:ℂ))*(W s).2=0:=F.unique d
    exact Prod.ext (field0 s p) ((mul_eq_zero.mp J).resolve_left nz)
#print axioms signedWork_d
#print axioms zero_work_unique
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

