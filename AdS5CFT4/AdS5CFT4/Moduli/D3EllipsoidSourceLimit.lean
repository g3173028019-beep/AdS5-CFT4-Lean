import AdS5CFT4.Moduli.D3EllipsoidPositiveSource
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual far-field quadrupole of an arbitrary positive finite
bounded Cartesian source. Use the exact even pair of original
D3 Green kernels, thereby not assuming a separately vanishing
dipole. A uniform bound makes the continuum moment limit rigorous. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Set Finset MeasureTheory
open scoped BigOperators Topology
def denShift (v b c:ℝ):ℝ:=2*c-4*b^2+v*c^2
def evenKernel (v b c:ℝ):ℝ:=((1+v*c)^2+4*v*b^2)/((1+v*c)^2-4*v*b^2)^2
def evenCorrection (v b c:ℝ):ℝ:=
    (12*b^2-2*c-v*(c^2+denShift v b c^2))/(1+v*denShift v b c)^2
theorem evenKernel_original {v b c:ℝ}(vn:0≤v)
    (p:(1+v*c)^2-4*v*b^2≠0):
    evenKernel v b c=(((1-2*sqrt v*b+v*c)^2)⁻¹+
      ((1+2*sqrt v*b+v*c)^2)⁻¹)/2:=by
  have E:(1-2*sqrt v*b+v*c)*(1+2*sqrt v*b+v*c)=(1+v*c)^2-4*v*b^2:=by
    calc _=(1+v*c)^2-4*(sqrt v)^2*b^2:=by ring
      _=_:=by rw [sq_sqrt vn]
  have xy:(1-2*sqrt v*b+v*c)*(1+2*sqrt v*b+v*c)≠0:=E.symm ▸ p
  have l:1-2*sqrt v*b+v*c≠0:=(mul_ne_zero_iff.mp xy).1
  have r:1+2*sqrt v*b+v*c≠0:=(mul_ne_zero_iff.mp xy).2
  have B:(1+v*c)^2+4*v*b^2=
      ((1-2*sqrt v*b+v*c)^2+(1+2*sqrt v*b+v*c)^2)/2:=by
    calc _=(1+v*c)^2+4*(sqrt v)^2*b^2:=by rw [sq_sqrt vn]
      _=_:=by ring
  unfold evenKernel
  rw [B,←E,mul_pow]
  field_simp [l,r] <;>ring
theorem exact_even_remainder (v b c:ℝ)(p:1+v*denShift v b c≠0):
    evenKernel v b c=1+v*evenCorrection v b c:=by
  unfold evenKernel evenCorrection
  rw [show (1+v*c)^2-4*v*b^2=1+v*denShift v b c by unfold denShift;ring]
  field_simp [p]
  unfold denShift
  ring
theorem evenCorrection_limit (b c:ℝ):
    Tendsto (fun v=>evenCorrection v b c) (𝓝[>]0) (𝓝 (12*b^2-2*c)):=by
  have C:ContinuousAt (fun v=>evenCorrection v b c) 0:=by
    unfold evenCorrection denShift
    fun_prop (disch:=norm_num)
  have H:Tendsto (fun v=>evenCorrection v b c) (𝓝[>]0) (𝓝 (evenCorrection 0 b c)):=C.tendsto.mono_left nhdsWithin_le_nhds
  simpa [evenCorrection] using H
theorem denShift_bound {v b c C:ℝ}(Cp:0<C)(vn:0≤v)(vs:v*C≤1/16)(bc:b^2≤c)(cc:c≤C):
    |denShift v b c|≤7*C:=by
  have cn:0≤c:=(sq_nonneg b).trans bc
  have vC:v*c≤1:=(mul_le_mul_of_nonneg_left cc vn).trans (vs.trans (by norm_num))
  have e:v*c^2≤C:=by calc v*c^2=(v*c)*c:=by ring
      _≤1*c:=mul_le_mul_of_nonneg_right vC cn
      _≤C:=by simpa using cc
  unfold denShift
  rw [abs_le]
  constructor <;>linarith [sq_nonneg b,show 0≤v*c^2 by positivity]
theorem denominator_bound {v b c C:ℝ}(Cp:0<C)(vn:0≤v)(vs:v*C≤1/16)(bc:b^2≤c)(cc:c≤C):
    1/2≤1+v*denShift v b c:=by
  have h:-(7*C)≤denShift v b c:=(abs_le.mp (denShift_bound Cp vn vs bc cc)).1
  have e:=mul_le_mul_of_nonneg_left h vn
  linarith
theorem correction_bound {v b c C:ℝ}(Cp:0<C)(vn:0≤v)(vs:v*C≤1/16)(bc:b^2≤c)(cc:c≤C):
    |evenCorrection v b c|≤72*C:=by
  have cn:0≤c:=(sq_nonneg b).trans bc
  have D:=denominator_bound Cp vn vs bc cc
  have Dp:0<1+v*denShift v b c:=lt_of_lt_of_le (by norm_num) D
  have h:=abs_le.mp (denShift_bound Cp vn vs bc cc)
  have dn:0≤7*C+denShift v b c:=by linarith [h.1]
  have dd:(denShift v b c)^2≤49*C^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) dn]
  have cc2:c^2≤C^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr cc) (by positivity:0≤C+c)]
  have h1:v*(c^2+(denShift v b c)^2)≤50*C/16:=by
    calc _≤v*(50*C^2):=mul_le_mul_of_nonneg_left (by linarith) vn
      _=50*C*(v*C):=by ring
      _≤50*C*(1/16):=mul_le_mul_of_nonneg_left vs (by positivity)
      _=_:=by ring
  have num:|12*b^2-2*c-v*(c^2+(denShift v b c)^2)|≤18*C:=by
    rw [abs_le]
    have nn:0≤v*(c^2+(denShift v b c)^2):=by positivity
    constructor <;>linarith [sq_nonneg b]
  have ddp:(1/4:ℝ)≤(1+v*denShift v b c)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr D) (by linarith:0≤1+v*denShift v b c+1/2)]
  unfold evenCorrection
  rw [abs_div,abs_of_nonneg (sq_nonneg (1+v*denShift v b c))]
  apply (div_le_iff₀ (sq_pos_of_pos Dp)).mpr
  exact num.trans (by
    calc 18*C=(72*C)*(1/4):=by ring
      _≤_:=mul_le_mul_of_nonneg_left ddp (by positivity))
theorem cartSq_bound {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){x:R6}(hx:Cap a j x):
    cartSq x≤∑i:Fin 6,a i:=sum_le_sum (fun i _=>actual_cap_coord_bound az ap hx i)
theorem cartSq_coord (x:R6)(i:Fin 6):x i^2≤cartSq x:=
  single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i)
def integratedEven (μ:Measure R6)(i:Fin 6)(v:ℝ):ℝ:=
    ∫x,evenKernel v (x i) (cartSq x) ∂μ
theorem actual_source_quadrupole {μ:Measure R6}[IsProbabilityMeasure μ]
    {C:ℝ}(Cp:0<C)(bound:∀ᵐ x ∂μ,cartSq x≤C)(i:Fin 6):
    Tendsto (fun v=>(integratedEven μ i v-1)/v) (𝓝[>]0) (𝓝 (quadRead μ i)):=by
  have boundE:∀ᶠ v in 𝓝[>] (0:ℝ),∀ᵐ x ∂μ,‖evenCorrection v (x i) (cartSq x)‖≤72*C:=by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0<1/(16*C) by positivity)] with v vp vs
    have hh:v*C≤1/16:=by
      have h: v<1/(16*C):=vs.2
      have q: v*(16*C)<1:=(lt_div_iff₀ (by positivity :0<16*C)).mp h
      linarith
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs]
    exact correction_bound Cp (show 0<v from vp).le hh (cartSq_coord x i) hx
  have H:Tendsto (fun v=>∫x,evenCorrection v (x i) (cartSq x) ∂μ)
      (𝓝[>]0) (𝓝 (quadRead μ i)):=by
    unfold quadRead
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>72*C)
    · apply Eventually.of_forall;intro v
      have M:Measurable (fun x:R6=>evenCorrection v (x i) (cartSq x)):=by unfold evenCorrection denShift cartSq;fun_prop
      exact M.aestronglyMeasurable
    · exact boundE
    · exact integrable_const _
    · exact Eventually.of_forall (fun x=>evenCorrection_limit (x i) (cartSq x))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,boundE,Ioo_mem_nhdsGT (show 0<1/(16*C) by positivity)] with v vp ev vs
  have vpos:0<v:=vp
  have hh:v*C≤1/16:=by
    have h: v<1/(16*C):=vs.2
    have q: v*(16*C)<1:=(lt_div_iff₀ (by positivity :0<16*C)).mp h
    linarith
  have M:Measurable (fun x:R6=>evenCorrection v (x i) (cartSq x)):=by unfold evenCorrection denShift cartSq;fun_prop
  have I:Integrable (fun x:R6=>evenCorrection v (x i) (cartSq x)) μ:=
    Integrable.of_bound M.aestronglyMeasurable (72*C) ev
  have E: (fun x:R6=>evenKernel v (x i) (cartSq x))=ᵐ[μ]
      (fun x=>1+v*evenCorrection v (x i) (cartSq x)):=by
    filter_upwards [bound] with x hx
    exact exact_even_remainder _ _ _ (by have h:=denominator_bound Cp vpos.le hh (cartSq_coord x i) hx;linarith)
  unfold integratedEven
  rw [integral_congr_ae E,integral_add (integrable_const _) (I.const_mul _),integral_const,integral_const_mul]
  simp
  field_simp [vpos.ne']
#print axioms evenKernel_original
#print axioms actual_source_quadrupole
end AdS5CFT4.Moduli.Ellipsoid
