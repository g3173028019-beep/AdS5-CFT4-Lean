import AdS5CFT4.Gauge.TensorStaticCurvature
/-! Static positive work is a different endpoint from Re q>0.
For k=0 it forces only the current to vanish, and the UV source fixes the
remaining constant. For real k≠0 both field and current vanish under
zero work at both physical endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open scoped Topology ComplexConjugate
def staticWork (W:UP):ℝ:=(workC W).re
def staticWorkDensity (k s:ℝ) (W:UP):ℝ:=
  s^3/black s*Euclidean.absSq W.2+k^2/s^3*Euclidean.absSq W.1
theorem static_work_d {k:ℝ} {W:ℝ→UP} (D:Solves 0 k W) {s:ℝ} (hs:s∈exterior):
    HasDerivAt (fun t=>staticWork (W t)) (staticWorkDensity k s (W s)) s:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s (actual_complex_work D hs)).congr_deriv
  unfold staticWorkDensity
  simp only [zero_pow (by norm_num:2≠0),zero_div,zero_add,reCLM_apply]
  rw [show (↑k:ℂ)^2/(s:ℂ)^3=(k^2/s^3:ℝ) by push_cast;rfl,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]
theorem static_density_pos (k:ℝ) {s:ℝ} (hs:s∈exterior) (W:UP):
    0≤staticWorkDensity k s W ∧ (staticWorkDensity k s W=0→W.2=0) ∧
      (k≠0→staticWorkDensity k s W=0→W.1=0):=by
  have a:0<s^3/black s:=div_pos (pow_pos hs.1 _) (bpos ⟨hs.1.le,hs.2⟩)
  have b:0≤k^2/s^3:=div_nonneg (sq_nonneg _) (pow_nonneg hs.1.le _)
  have F:=Euclidean.absSq_nonneg W.1
  have J:=Euclidean.absSq_nonneg W.2
  refine ⟨add_nonneg (mul_nonneg a.le J) (mul_nonneg b F),?_,?_⟩
  · intro E
    have Z:s^3/black s*Euclidean.absSq W.2=0:=by unfold staticWorkDensity at E;linarith [mul_nonneg a.le J,mul_nonneg b F]
    exact Euclidean.absSq_eq_zero ((mul_eq_zero.mp Z).resolve_left a.ne')
  · intro n E
    have Z:k^2/s^3*Euclidean.absSq W.1=0:=by unfold staticWorkDensity at E;linarith [mul_nonneg a.le J,mul_nonneg b F]
    exact Euclidean.absSq_eq_zero ((mul_eq_zero.mp Z).resolve_left (div_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ hs.1.ne')))
theorem static_work_zero {k:ℝ} {W:ℝ→UP} (D:Solves 0 k W)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,staticWorkDensity k s (W s)=0:=by
  have C:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by
    simpa only [Complex.zero_re] using Complex.continuous_re.continuousAt (x:=(0:ℂ)) |>.tendsto
  have U:Tendsto (fun s=>staticWork (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=C.comp UV
  have I0:Tendsto (fun s=>staticWork (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=C.comp IR
  have mon:MonotoneOn (fun s=>staticWork (W s)) exterior:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s h=>(static_work_d D h).continuousAt.continuousWithinAt)
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;exact (static_work_d D h).differentiableAt.differentiableWithinAt
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;rw [(static_work_d D h).deriv];exact (static_density_pos k h _).1
  have Z(s:ℝ) (h:s∈exterior):staticWork (W s)=0:=by
    apply le_antisymm
    · apply ge_of_tendsto I0
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds h.2)] with t ht a
      exact mon h ⟨h.1.trans a,ht⟩ a.le
    · apply le_of_tendsto U
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds h.1)] with t ht a
      exact mon ⟨ht,a.trans h.2⟩ h a.le
  intro s h
  have E:HasDerivAt (fun t=>staticWork (W t)) 0 s:=by
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht;exact Z t ht
  exact (static_work_d D h).unique E
theorem static_no_source {k:ℝ} {W:ℝ→UP} (D:Solves 0 k W)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0))
    (source:Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  have Z:=static_work_zero D UV IR
  have J(s:ℝ) (h:s∈exterior):(W s).2=0:=(static_density_pos k h _).2.1 (Z s h)
  intro s h
  by_cases n:k=0
  · have V(t:ℝ) (ht:t∈exterior):HasDerivAt (fun x=>(W x).1) 0 t:=by
      have F:HasDerivAt (fun u=>(W u).1) (canonicalRow 0 k t (W t)).1 t:=by simpa using (D t ht).hasFDerivAt.fst.hasDerivAt
      apply F.congr_deriv
      unfold canonicalRow;rw [J t ht,mul_zero]
    have E:EqOn (fun t=>(W t).1) (fun _=>(W s).1) exterior:=by
      apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht=>(V t ht).differentiableAt.differentiableWithinAt)
        (differentiableOn_const (c:=(W s).1))
      · intro t ht;rw [(V t ht).deriv,deriv_const]
      · exact h
      · rfl
    have L:∀ᶠ t:ℝ in 𝓝[>] 0,(W t).1=(W s).1:=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t a b
      exact E ⟨a,b⟩
    exact Prod.ext (tendsto_nhds_unique (source.congr' L) tendsto_const_nhds).symm (J s h)
  · exact Prod.ext ((static_density_pos k h _).2.2 n (Z s h)) (J s h)
#print axioms static_no_source
end AdS5CFT4.Gauge.TensorMomentum.Static
