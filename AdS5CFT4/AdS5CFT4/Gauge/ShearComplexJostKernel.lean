import AdS5CFT4.Gauge.ShearEuclJostKernel
/-! Actual horizon Volterra band for arbitrary Re q>0, corresponding to
Im ω>0 for q=−iω. Its norm domination is rigorously reduced to the
already checked real damped kernel using |exp z|=exp(Re z), not by a
formal analytic continuation of an unknown solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
def decayC (q:ℂ) (B:Band) (t:ℝ):ℂ:=if t<1 then Complex.exp (-2*q*(T (rad B t):ℂ)) else 0
def growC (q:ℂ) (B:Band) (t:ℝ):ℂ:=Complex.exp (2*q*(T (rad B t):ℂ))
theorem decayC_norm (q:ℂ) (B:Band) (t:ℝ):‖decayC q B t‖=Euclidean.decay q.re B t:=by
  unfold decayC Euclidean.decay;split_ifs with p
  · rw [Complex.norm_exp];congr 1;simp [Complex.mul_re]
  · simp
theorem growC_norm (q:ℂ) (B:Band) (t:ℝ):‖growC q B t‖=Euclidean.grow q.re B t:=by
  unfold growC Euclidean.grow;rw [Complex.norm_exp];congr 1;simp [Complex.mul_re]
theorem kernelC_bound {q:ℂ} (h:0<q.re) (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    ‖growC q B t*decayC q B y‖≤1:=by
  rw [norm_mul,growC_norm,decayC_norm];exact (Euclidean.kernel_bound h B ht hy p).2
theorem kernelC_diagonal (q:ℂ) (B:Band) {t:ℝ} (h:t<1):growC q B t*decayC q B t=1:=by
  unfold growC decayC;rw [if_pos h,←Complex.exp_add];simp
theorem decayC_measurable (q:ℂ) (B:Band):Measurable (decayC q B):=by
  have M:= (rad_cont B).measurable
  have Tm:Measurable T:=by unfold T;fun_prop
  have C:Measurable (fun t:ℝ=>Complex.exp (-2*q*(T (rad B t):ℂ))):=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (Tm.comp M)))
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) C measurable_const
theorem growC_contAt {t:ℝ} (h:t<1) (q:ℂ) (B:Band):ContinuousAt (growC q B) t:=by
  have p:=rad_interior B h
  have c:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp (rad_cont B).continuousAt
  exact Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp c).const_mul (2*q))
theorem decayC_contAt {t:ℝ} (h:t<1) (q:ℂ) (B:Band):ContinuousAt (decayC q B) t:=by
  have p:=rad_interior B h
  have c:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp (rad_cont B).continuousAt
  have d:ContinuousAt (fun x:ℝ=>Complex.exp (-2*q*(T (rad B x):ℂ))) t:=
    Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp c).const_mul (-2*q))
  apply d.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds h] with x hx;exact if_pos hx
def dAmpC (q:ℂ) (B:Band) (U:S) (t:ℝ):ℂ:=decayC q B t*amp B U t
theorem dAmpC_measurable (q:ℂ) (B:Band) (U:S):Measurable (dAmpC q B U):=
  (decayC_measurable q B).mul (amp_cont B U).measurable
theorem dAmpC_bound {q:ℂ} (h:0<q.re) (B:Band) (U:S) (t:ℝ):‖dAmpC q B U t‖≤cap B U:=by
  unfold dAmpC;rw [norm_mul,decayC_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Euclidean.decay_le_one h B t)).trans (amp_bound B U t)
theorem dAmpC_contAt {t:ℝ} (h:t<1) (q:ℂ) (B:Band) (U:S):ContinuousAt (dAmpC q B U) t:=(decayC_contAt h q B).mul (amp_cont B U).continuousAt
def growTailC (q:ℂ) (B:Band) (U:S) (t:ℝ):ℂ:=growC q B t*tail (dAmpC q B U) t
theorem growTailC_bound {q:ℂ} (h:0<q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖growTailC q B U t‖≤cap B U*(1-t):=by
  unfold growTailC tail;rw [←intervalIntegral.integral_const_mul]
  have K:‖∫ y in t..1,growC q B t*dAmpC q B U y‖≤cap B U*|1-t|:=intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy=>by
      rw [uIoc_of_le ht.2] at hy
      have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
      unfold dAmpC;rw [←mul_assoc,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (kernelC_bound h B ht p hy.1.le)).trans (amp_bound B U y))
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at K;exact K
theorem growTailC_cont {q:ℂ} (h:0<q.re) (B:Band) (U:S):
    ContinuousOn (growTailC q B U) (Icc (0:ℝ) 1):=by
  have C:=tail_cont (dAmpC_measurable q B U) (dAmpC_bound h B U)
  intro t ht;rcases ht.2.eq_or_lt with e|e
  · subst t
    have z:growTailC q B U 1=0:=by simp [growTailC,tail_end]
    change Tendsto (growTailC q B U) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (growTailC q B U 1))
    rw [z];apply tendsto_iff_norm_sub_tendsto_zero.mpr;simp only [sub_zero]
    have D:ContinuousAt (fun t:ℝ=>cap B U*(1-t)) 1:=continuous_const.continuousAt.mul (continuous_const.continuousAt.sub continuous_id.continuousAt)
    have K:Tendsto (fun t:ℝ=>cap B U*(1-t)) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0):=by
      simpa using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Icc (0:ℝ) 1))
    apply squeeze_zero' _ _ K
    · exact Eventually.of_forall fun _=>norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx;exact growTailC_bound h B U hx
  · exact (growC_contAt e q B).continuousWithinAt.mul (C t ht)
#print axioms kernelC_bound
#print axioms growTailC_cont
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

