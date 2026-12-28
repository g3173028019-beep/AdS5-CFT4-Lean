import AdS5CFT4.Gauge.HotShearVolterra
/-! Static compact integral for the spherical tensor, x=1−H²/r².
The exact radial weight has a removable horizon endpoint. The
inner weighted average admits a genuine bounded parametrization,
including the UV endpoint by dominated convergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open Real Set Filter MeasureTheory
open scoped Topology Interval
abbrev Space:=C(Seg,ℝ)
def den(x:Seg)(t:ℝ):ℝ:=1-x+(x:ℝ)*(clip t:ℝ)
lemma den_lower(x:Seg)(t:ℝ):(clip t:ℝ)≤den x t:=by
  unfold den
  linarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr (clip t).property.2)]
def y(x:Seg)(t:ℝ):ℝ:=(x:ℝ)*(clip t:ℝ)/den x t
lemma y_range(x:Seg)(t:ℝ):0≤y x t ∧ y x t≤x:=by
  have P:0≤den x t:=(clip t).property.1.trans (den_lower x t)
  constructor
  · exact div_nonneg (mul_nonneg x.property.1 (clip t).property.1) P
  · by_cases E:den x t=0
    · simp [y,E,x.property.1]
    · apply (div_le_iff₀ (lt_of_le_of_ne P (Ne.symm E))).2
      exact mul_le_mul_of_nonneg_left (den_lower x t) x.property.1
def sample(x:Seg)(t:ℝ):Seg:=⟨y x t,⟨(y_range x t).1,(y_range x t).2.trans x.property.2⟩⟩
theorem sample_m(x:Seg):Measurable (sample x):=by
  apply Measurable.subtype_mk
  unfold y den
  have C:Measurable (fun t:ℝ=>(clip t:ℝ)):=(continuous_subtypeVal.comp clipC).measurable
  exact (measurable_const.mul C).div (measurable_const.add (measurable_const.mul C))
theorem sample_x_cont {t:ℝ}(ht:0<(clip t:ℝ)):Continuous (fun x:Seg=>sample x t):=by
  apply Continuous.subtype_mk
  unfold y
  have A:Continuous (fun x:Seg=>(x:ℝ)*(clip t:ℝ)):=continuous_subtypeVal.mul continuous_const
  have B:Continuous (fun x:Seg=>den x t):=by unfold den;fun_prop
  exact A.div B (fun x=>(ht.trans_le (den_lower x t)).ne')
def avg(f:Space)(x:Seg):ℝ:=∫ t in (0:ℝ)..1,f (sample x t)
theorem avg_cont(f:Space):Continuous (avg f):=by
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖f‖)
  · intro x
    exact (f.continuous.measurable.comp (sample_m x)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun t _=>f.norm_coe_le_norm _
  · exact intervalIntegrable_const
  apply Eventually.of_forall
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hp:0<(clip t:ℝ):=by rw [clip,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)];exact ht.1
  exact f.continuous.comp (sample_x_cont hp)
theorem avg_integrable(f:Space)(x:Seg):IntervalIntegrable (fun t=>f (sample x t)) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (integrableOn_const (C:=‖f‖) (by simp)).mono'
  · exact (f.continuous.measurable.comp (sample_m x)).aestronglyMeasurable
  · exact Eventually.of_forall fun t=>f.norm_coe_le_norm _
theorem avg_bound(f:Space)(x:Seg):‖avg f x‖≤‖f‖:=by
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (fun t _=>f.norm_coe_le_norm _)).trans_eq (by norm_num)
theorem avg_sub(f g:Space)(x:Seg):avg (f-g) x=avg f x-avg g x:=by
  unfold avg
  rw [←intervalIntegral.integral_sub (avg_integrable f x) (avg_integrable g x)]
  rfl
theorem avg_ge_one(f:Space)(hf:∀x,1≤f x)(x:Seg):1≤avg f x:=by
  have H:=intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c:=(1:ℝ))) (avg_integrable f x) (fun t _=>hf (sample x t))
  simpa [avg] using H
def coef(a:ℝ)(x:Seg):ℝ:=2/(a+(1-x)*(a+1))
theorem coef_pos {a:ℝ}(ha:0<a)(x:Seg):0<coef a x:=by
  have X:0≤1-(x:ℝ):=sub_nonneg.mpr x.property.2
  unfold coef
  positivity
theorem coef_bound {a:ℝ}(ha:0<a)(x:Seg):coef a x≤2/a:=by
  unfold coef
  apply div_le_div_of_nonneg_left (by norm_num) ha
  have E:0≤1-(x:ℝ):=sub_nonneg.mpr x.property.2
  exact le_add_of_nonneg_right (mul_nonneg E (by linarith))
def derivOp(a:ℝ)(f:Space)(x:Seg):ℝ:=coef a x*avg f x
theorem derivOp_cont {a:ℝ}(ha:0<a)(f:Space):Continuous (derivOp a f):=by
  have A:Continuous (coef a):=by
    unfold coef
    have D:Continuous (fun x:Seg=>a+(1-(x:ℝ))*(a+1)):=
      continuous_const.add ((continuous_const.sub continuous_subtypeVal).mul continuous_const)
    exact continuous_const.div D (fun x=>(add_pos_of_pos_of_nonneg ha
      (mul_nonneg (sub_nonneg.mpr x.property.2) (show 0≤a+1 by linarith))).ne')
  exact A.mul (avg_cont f)
theorem derivOp_bound {a:ℝ}(ha:0<a)(f:Space)(x:Seg):‖derivOp a f x‖≤(2/a)*‖f‖:=by
  unfold derivOp
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (coef_pos ha x)]
  exact mul_le_mul (coef_bound ha x) (avg_bound f x) (norm_nonneg _) (div_nonneg (by norm_num) ha.le)
theorem derivOp_sub(a:ℝ)(f g:Space)(x:Seg):
    derivOp a (f-g) x=derivOp a f x-derivOp a g x:=by
  unfold derivOp
  rw [avg_sub]
  ring
#print axioms avg_cont
#print axioms avg_ge_one
#print axioms derivOp_bound
end AdS5CFT4.Gauge.SphereTensor
