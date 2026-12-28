import AdS5CFT4.Gauge.TensorMomentumCanonical
/-! A unified coercive complex canonical work identity at nonzero real
spatial momentum. Multiplication by conjugate q avoids a case split
into purely imaginary and oscillatory modes:
Re(d(conj q conj φ J)/ds)=Re q [s³|J|²/f+(|q|²/f+k²)|φ|²/s³].
Thus there are no source-free growing tensor modes for any k∈ℝ. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open scoped Topology ComplexConjugate
def Solves (q:ℂ) (k:ℝ) (W:ℝ→UP):Prop:=
  ∀s∈exterior,HasDerivAt W (canonicalRow q k s (W s)) s
def weightedWork (q:ℂ) (W:UP):ℝ:=(conj q*workC W).re
def density (q:ℂ) (k s:ℝ) (W:UP):ℝ:=
  q.re*(s^3/black s*Euclidean.absSq W.2+
       (Euclidean.absSq q/black s+k^2)/s^3*Euclidean.absSq W.1)
theorem actual_complex_work {q:ℂ} {k:ℝ} {W:ℝ→UP} (D:Solves q k W) {s:ℝ} (p:s∈exterior):
    HasDerivAt (fun t=>workC (W t))
      ((s^3/black s:ℝ)*(Euclidean.absSq (W s).2:ℂ)+
        (q^2/(black s:ℂ)+(k:ℂ)^2)/(s:ℂ)^3*(Euclidean.absSq (W s).1:ℂ)) s:=by
  have V:=D s p
  have F:HasDerivAt (fun t=>(W t).1) (canonicalRow q k s (W s)).1 s:=by simpa using V.hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(W t).2) (canonicalRow q k s (W s)).2 s:=by simpa using V.hasFDerivAt.snd.hasDerivAt
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F
  apply (C.mul J).congr_deriv
  have e:((s:ℂ)^3/(black s:ℂ))=(s^3/black s:ℝ):=by push_cast;rfl
  have K(z:ℂ):conj z*z=(Euclidean.absSq z:ℂ):=by
    apply Complex.ext
    · change (conj z*z).re=Euclidean.absSq z
      simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,Euclidean.absSq] <;>ring
    · simp [Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
  unfold canonicalRow;rw [e]
  change conj ((s^3/black s:ℝ)*(W s).2)*(W s).2+
    conj (W s).1*((q^2/(black s:ℂ)+(k:ℂ)^2)/(s:ℂ)^3*(W s).1)=_
  rw [map_mul,Complex.conj_ofReal]
  calc _=(s^3/black s:ℝ)*(conj (W s).2*(W s).2)+
      ((q^2/(black s:ℂ)+(k:ℂ)^2)/(s:ℂ)^3)*(conj (W s).1*(W s).1):=by ring
    _=_:=by rw [K,K]
theorem weighted_work_deriv {q:ℂ} {k:ℝ} {W:ℝ→UP} (D:Solves q k W) {s:ℝ} (p:s∈exterior):
    HasDerivAt (fun t=>weightedWork q (W t)) (density q k s (W s)) s:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s ((actual_complex_work D p).const_mul (conj q))).congr_deriv
  unfold density Euclidean.absSq
  have f:(black s)≠0:=(bpos ⟨p.1.le,p.2⟩).ne'
  simp only [reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,pow_two,
    zero_mul,mul_zero,zero_add,add_zero]
  field_simp [f,p.1.ne'] <;>ring
theorem density_pos {q:ℂ} (hq:0<q.re) (k:ℝ) {s:ℝ} (p:s∈exterior) (W:UP):
    0≤density q k s W ∧ (density q k s W=0→W=0):=by
  have f:=bpos ⟨p.1.le,p.2⟩
  have a:0<s^3/black s:=div_pos (pow_pos p.1 _) f
  have n:0<Euclidean.absSq q:=by
    unfold Euclidean.absSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) (sq_nonneg _)
  have b:0<(Euclidean.absSq q/black s+k^2)/s^3:=div_pos (add_pos_of_pos_of_nonneg (div_pos n f) (sq_nonneg _)) (pow_pos p.1 _)
  have F:=Euclidean.absSq_nonneg W.1
  have J:=Euclidean.absSq_nonneg W.2
  constructor
  · exact mul_nonneg hq.le (add_nonneg (mul_nonneg a.le J) (mul_nonneg b.le F))
  · intro e;unfold density at e
    have Z: s^3/black s*Euclidean.absSq W.2+(Euclidean.absSq q/black s+k^2)/s^3*Euclidean.absSq W.1=0:=(mul_eq_zero.mp e).resolve_left hq.ne'
    have F0:(Euclidean.absSq q/black s+k^2)/s^3*Euclidean.absSq W.1=0:=by linarith [mul_nonneg a.le J,mul_nonneg b.le F]
    have J0:s^3/black s*Euclidean.absSq W.2=0:=by linarith
    exact Prod.ext (Euclidean.absSq_eq_zero ((mul_eq_zero.mp F0).resolve_left b.ne')) (Euclidean.absSq_eq_zero ((mul_eq_zero.mp J0).resolve_left a.ne'))
theorem no_growing_tensor {q:ℂ} (hq:0<q.re) {k:ℝ} {W:ℝ→UP} (D:Solves q k W)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  have R:Tendsto (fun z:ℂ=>(conj q*z).re) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun z:ℂ=>(conj q*z).re):=Complex.continuous_re.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero,Complex.zero_re] using (C.continuousAt (x:=(0:ℂ))).tendsto
  have u:Tendsto (fun s=>weightedWork q (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=R.comp UV
  have i:Tendsto (fun s=>weightedWork q (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp IR
  have mono:MonotoneOn (fun s=>weightedWork q (W s)) exterior:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s h=>(weighted_work_deriv D h).continuousAt.continuousWithinAt)
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;exact (weighted_work_deriv D h).differentiableAt.differentiableWithinAt
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;rw [(weighted_work_deriv D h).deriv];exact (density_pos hq k h _).1
  have Z (s:ℝ) (p:s∈exterior):weightedWork q (W s)=0:=by
    apply le_antisymm
    · apply ge_of_tendsto i
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds p.2)] with t ht a
      exact mono p ⟨p.1.trans a,ht⟩ a.le
    · apply le_of_tendsto u
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds p.1)] with t ht a
      exact mono ⟨ht,a.trans p.2⟩ p a.le
  intro s p
  have E:HasDerivAt (fun t=>weightedWork q (W t)) 0 s:=by
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds p.1 p.2] with t ht;exact Z t ht
  exact (density_pos hq k p _).2 ((weighted_work_deriv D p).unique E)
#print axioms weighted_work_deriv
#print axioms no_growing_tensor
end AdS5CFT4.Gauge.TensorMomentum

