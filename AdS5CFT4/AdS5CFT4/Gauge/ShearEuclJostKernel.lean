import AdS5CFT4.Gauge.ShearRealJostTail
/-! # Euclidean regular horizon branch for every Q>0
Use positive optical tortoise and the actual exponentially damped
Volterra kernel (1−e^{-2Q(T(y)−T(x))})/(2Q). Its bounded product is
controlled on the closed physical horizon band even when the
separate growing exponential has no finite horizon limit.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Real Complex Set Filter MeasureTheory
open RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
def decay (Q:ℝ) (B:Band) (t:ℝ):ℝ:=if t<1 then Real.exp (-2*Q*T (rad B t)) else 0
def grow (Q:ℝ) (B:Band) (t:ℝ):ℝ:=Real.exp (2*Q*T (rad B t))
theorem decay_nonneg (Q:ℝ) (B:Band) (t:ℝ):0≤decay Q B t:=by unfold decay;split_ifs <;>positivity
theorem decay_le_one {Q:ℝ} (h:0<Q) (B:Band) (t:ℝ):decay Q B t≤1:=by
  unfold decay;split_ifs with p
  · apply Real.exp_le_one_iff.mpr
    have s:=rad_interior B p
    have e:0≤T (rad B t):=s.1.le.trans (T_ge s)
    nlinarith [mul_nonneg h.le e]
  · norm_num
theorem grow_pos (Q:ℝ) (B:Band) (t:ℝ):0<grow Q B t:=Real.exp_pos _
theorem rad_mono (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (h:t≤y):
    rad B t≤rad B y:=by
  have a:(clip t:ℝ)=t:=congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have b:(clip y:ℝ)=y:=congrArg Subtype.val (projIcc_of_mem zero_le_one hy)
  unfold rad;rw [a,b];exact add_le_add_right (mul_le_mul_of_nonneg_left h (width_pos B).le) _
theorem kernel_bound {Q:ℝ} (h:0<Q) (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    0≤grow Q B t*decay Q B y ∧ grow Q B t*decay Q B y≤1:=by
  refine ⟨mul_nonneg (grow_pos Q B t).le (decay_nonneg Q B y),?_⟩
  by_cases e:y<1
  · have s:=rad_interior B (p.trans_lt e);have r:=rad_interior B e
    have m:=T_strict.monotoneOn s r (rad_mono B ht hy p)
    unfold grow decay;rw [if_pos e,←Real.exp_add];apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg h.le (sub_nonneg.mpr m)]
  · simp [decay,e]
theorem kernel_diagonal (Q:ℝ) (B:Band) {t:ℝ} (h:t<1):
    grow Q B t*decay Q B t=1:=by
  unfold grow decay;rw [if_pos h,←Real.exp_add];simp
theorem decay_measurable (Q:ℝ) (B:Band):Measurable (decay Q B):=by
  have M:= (rad_cont B).measurable
  have Tm:Measurable T:=by unfold T;fun_prop
  have C:Measurable (fun t:ℝ=>Real.exp (-2*Q*T (rad B t))):=Real.continuous_exp.measurable.comp (measurable_const.mul (Tm.comp M))
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) C measurable_const
theorem grow_contAt {t:ℝ} (h:t<1) (Q:ℝ) (B:Band):ContinuousAt (grow Q B) t:=by
  have p:=rad_interior B h
  have c:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp (rad_cont B).continuousAt
  exact Real.continuous_exp.continuousAt.comp (c.const_mul (2*Q))
theorem decay_contAt {t:ℝ} (h:t<1) (Q:ℝ) (B:Band):ContinuousAt (decay Q B) t:=by
  have p:=rad_interior B h
  have c:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp (rad_cont B).continuousAt
  have d:ContinuousAt (fun x:ℝ=>Real.exp (-2*Q*T (rad B x))) t:=Real.continuous_exp.continuousAt.comp (c.const_mul (-2*Q))
  apply d.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds h] with x hx;exact if_pos hx
def dAmp (Q:ℝ) (B:Band) (U:S) (t:ℝ):ℂ:=(decay Q B t:ℂ)*amp B U t
theorem dAmp_measurable (Q:ℝ) (B:Band) (U:S):Measurable (dAmp Q B U):=
  (Complex.continuous_ofReal.measurable.comp (decay_measurable Q B)).mul (amp_cont B U).measurable
theorem dAmp_bound {Q:ℝ} (h:0<Q) (B:Band) (U:S) (t:ℝ):‖dAmp Q B U t‖≤cap B U:=by
  unfold dAmp;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (decay_nonneg Q B t)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (decay_le_one h B t)).trans (amp_bound B U t)
theorem dAmp_contAt {t:ℝ} (h:t<1) (Q:ℝ) (B:Band) (U:S):ContinuousAt (dAmp Q B U) t:=
  (Complex.continuous_ofReal.continuousAt.comp (decay_contAt h Q B)).mul (amp_cont B U).continuousAt
def growTail (Q:ℝ) (B:Band) (U:S) (t:ℝ):ℂ:=(grow Q B t:ℂ)*tail (dAmp Q B U) t
theorem growTail_bound {Q:ℝ} (h:0<Q) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖growTail Q B U t‖≤cap B U*(1-t):=by
  unfold growTail tail;rw [←intervalIntegral.integral_const_mul]
  have K:‖∫ y in t..1,(grow Q B t:ℂ)*dAmp Q B U y‖≤cap B U*|1-t|:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=1)
    (f:=fun y=>(grow Q B t:ℂ)*dAmp Q B U y) (fun y hy=>by
      rw [uIoc_of_le ht.2] at hy
      have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
      obtain ⟨n,b⟩:=kernel_bound h B ht p hy.1.le
      unfold dAmp
      rw [←mul_assoc,←Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg n]
      exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (amp_bound B U y))
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at K;exact K
theorem growTail_cont {Q:ℝ} (h:0<Q) (B:Band) (U:S):
    ContinuousOn (growTail Q B U) (Icc (0:ℝ) 1):=by
  have C:=tail_cont (dAmp_measurable Q B U) (dAmp_bound h B U)
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · subst t
    have z:growTail Q B U 1=0:=by simp [growTail,tail_end]
    change Tendsto (growTail Q B U) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (growTail Q B U 1))
    rw [z];apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have D:ContinuousAt (fun t:ℝ=>cap B U*(1-t)) 1:=continuous_const.continuousAt.mul (continuous_const.continuousAt.sub continuous_id.continuousAt)
    have K:Tendsto (fun t:ℝ=>cap B U*(1-t)) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0):=by
      simpa using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Icc (0:ℝ) 1))
    apply squeeze_zero' _ _ K
    · exact Eventually.of_forall fun _=>norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact growTail_bound h B U hx
  · exact (Complex.continuous_ofReal.continuousAt.comp (grow_contAt e Q B)).continuousWithinAt.mul (C t ht)
#print axioms kernel_bound
#print axioms growTail_cont
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

