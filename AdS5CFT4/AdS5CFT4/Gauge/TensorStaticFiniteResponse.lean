import AdS5CFT4.Gauge.TensorStaticRemainder
/-! Actual static renormalized canonical current. The small-p
coefficient is obtained after removing the true UV power/log terms,
with a uniform O(p²) error in the finite response. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
def staticRemainder (p s:ℝ):ℂ:=
    if s∈Ioo (0:ℝ) 1 then (staticField p s-1+(p:ℂ)*(s:ℂ)^2/4)/(s:ℂ)^3 else 0
theorem staticRemainder_meas (p:ℝ):Measurable (staticRemainder p):=by
  unfold staticRemainder
  apply ContinuousOn.measurable_piecewise _ continuous_zero.continuousOn measurableSet_Ioo
  intro s hs
  have A:ContinuousAt (staticField p) s:=(ext_cont _).continuousAt
  have R:ContinuousAt (fun t:ℝ=>(t:ℂ)) s:=Complex.continuous_ofReal.continuousAt
  exact (((A.sub continuousAt_const).add ((continuousAt_const.mul (R.pow 2)).div_const _)).div
    (R.pow 3) (pow_ne_zero _ (ofReal_ne_zero.mpr hs.1.ne'))).continuousWithinAt
theorem staticRemainder_bound {p:ℝ} (h:p∈Icc (0:ℝ) 1) (s:ℝ):
    ‖staticRemainder p s‖≤2*p:=by
  by_cases hs:s∈Ioo (0:ℝ) 1
  · unfold staticRemainder;rw [if_pos hs,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    by_cases b:s≤1/2
    · apply (div_le_iff₀ (pow_pos hs.1 _)).mpr
      exact (field_remainder_small h ⟨hs.1.le,b⟩).trans (by nlinarith [mul_nonneg h.1 (pow_nonneg hs.1.le 3)])
    · have A:=static_field_small h (Ioo_subset_Icc_self hs)
      have B:‖(p:ℂ)*(s:ℂ)^2/4‖=p*s^2/4:=by
        rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.1,abs_of_pos hs.1]
        norm_num
      have C:‖staticField p s-1+(p:ℂ)*(s:ℂ)^2/4‖≤3*p*s^2/4:=
        (norm_add_le _ _).trans ((add_le_add A B.le).trans_eq (by ring))
      apply (div_le_iff₀ (pow_pos hs.1 _)).mpr
      refine C.trans ?_
      nlinarith [mul_nonneg (mul_nonneg h.1 (sq_nonneg s)) (show 0≤s-1/2 by linarith)]
  · unfold staticRemainder;rw [if_neg hs,norm_zero];linarith [h.1]
theorem inverse_cube_complex {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    (∫t in s..1,(1:ℂ)/(t:ℂ)^3)=(((1/s^2-1)/2:ℝ):ℂ):=by
  have E:(fun t:ℝ=>(1:ℂ)/(t:ℂ)^3)=(fun t=>((1/t^3:ℝ):ℂ)):=by funext t;push_cast;rfl
  rw [E,intervalIntegral.integral_ofReal,inverse_cube_int h.1 h.2.le]
theorem inverse_linear_complex {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    (∫t in s..1,(1:ℂ)/(t:ℂ))=-(Real.log s:ℂ):=by
  have E:(fun t:ℝ=>(1:ℂ)/(t:ℂ))=(fun t=>((1/t:ℝ):ℂ)):=by funext t;push_cast;rfl
  rw [E,intervalIntegral.integral_ofReal,integral_one_div_of_pos h.1 (by norm_num),one_div,Real.log_inv,Complex.ofReal_neg]
theorem inner_static_split {p:ℝ} (hp:p∈Icc (0:ℝ) 1) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    innerTail (staticMode p) s=(((1/s^2-1)/2:ℝ):ℂ)+(p:ℂ)/4*(Real.log s:ℂ)+tail (staticRemainder p) s:=by
  have B:IntervalIntegrable (fun t:ℝ=>(1:ℂ)/(t:ℂ)^3) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.2.le];intro t ht
    exact (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.pow 3)
      (pow_ne_zero _ (ofReal_ne_zero.mpr (h.1.trans_le ht.1).ne'))).continuousWithinAt
  have J:IntervalIntegrable (fun t:ℝ=>(p:ℂ)/4*(1/(t:ℂ))) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.2.le];intro t ht
    exact (continuousAt_const.mul (continuousAt_const.div Complex.continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr (h.1.trans_le ht.1).ne'))).continuousWithinAt
  have R:=bounded_interval (staticRemainder_meas p) (staticRemainder_bound hp) s 1
  unfold innerTail
  calc
    (∫t in s..1,innerFn (staticMode p) t)= (∫t in s..1,(1:ℂ)/(t:ℂ)^3-(p:ℂ)/4*(1/(t:ℂ))+staticRemainder p t):=by
      apply intervalIntegral.integral_congr_Ioo_of_le h.2.le
      intro t ht
      have T:t∈Ioo (0:ℝ) 1:=⟨h.1.trans ht.1,ht.2⟩
      unfold staticRemainder innerFn staticField;dsimp only;rw [if_pos T]
      field_simp [ofReal_ne_zero.mpr T.1.ne'] <;>ring
    _=_:=by rw [intervalIntegral.integral_add (B.sub J) R,intervalIntegral.integral_sub B J,intervalIntegral.integral_const_mul,
      inverse_cube_complex h,inverse_linear_complex h];unfold tail;ring
def staticSubtracted (p s:ℝ):ℂ:=
    staticCurrent p s+(p:ℂ)/(2*(s:ℂ)^2)+(p:ℂ)^2*(Real.log s:ℂ)/4
def staticResponse (p:ℝ):ℂ:=(p:ℂ)/2-(p:ℂ)*tail (staticRemainder p) 0
theorem static_response_exact {p:ℝ} (hp:p∈Icc (0:ℝ) 1) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    staticSubtracted p s=(p:ℂ)/2-(p:ℂ)*tail (staticRemainder p) s:=by
  unfold staticSubtracted staticCurrent;rw [inner_static_split hp h];push_cast
  field_simp [ofReal_ne_zero.mpr h.1.ne'] <;>ring
theorem remainder_tail_cont (p:ℝ) (hp:p∈Icc (0:ℝ) 1):ContinuousAt (tail (staticRemainder p)) 0:=by
  have C:=intervalIntegral.continuousOn_primitive_interval_left (bounded_integrable (staticRemainder_meas p) (staticRemainder_bound hp) (-1) 1)
  rw [uIcc_of_le (by norm_num:(-1:ℝ)≤1)] at C
  exact (C 0 (by norm_num)).continuousAt (mem_of_superset (Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)) Ioo_subset_Icc_self)
theorem actual_static_finite {p:ℝ} (hp:p∈Icc (0:ℝ) 1):
    Tendsto (staticSubtracted p) (𝓝[>] (0:ℝ)) (𝓝 (staticResponse p)):=by
  have T:=((remainder_tail_cont p hp).tendsto.const_mul (p:ℂ)).const_sub ((p:ℂ)/2)
  apply (T.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s a b
  exact (static_response_exact hp ⟨a,b⟩).symm
theorem static_response_error {p:ℝ} (hp:p∈Icc (0:ℝ) 1):
    ‖staticResponse p-(p:ℂ)/2‖≤2*p^2:=by
  unfold staticResponse
  rw [show (p:ℂ)/2-(p:ℂ)*tail (staticRemainder p) 0-(p:ℂ)/2= -((p:ℂ)*tail (staticRemainder p) 0) by ring,
    norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1]
  have B:=tail_bound (t:=0) (by norm_num) (staticRemainder_bound hp)
  simp only [sub_zero,mul_one] at B
  exact (mul_le_mul_of_nonneg_left B hp.1).trans_eq (by ring)
theorem static_response_slope :
    Tendsto (fun p:ℝ=>staticResponse p/(p:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℂ)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have T:Tendsto (fun p:ℝ=>2*p) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) : Tendsto (fun x:ℝ=>x) (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul 2
  apply squeeze_zero' _ _ T
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with p (h:0<p) hp
    have A:p∈Icc (0:ℝ) 1:=⟨h.le,hp.le⟩
    have E:staticResponse p/(p:ℂ)-1/2=(staticResponse p-(p:ℂ)/2)/(p:ℂ):=by field_simp [ofReal_ne_zero.mpr h.ne'] <;>ring
    rw [E,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact (div_le_div_of_nonneg_right (static_response_error A) h.le).trans_eq (by field_simp [h.ne'] <;>ring)
#print axioms actual_static_finite
#print axioms static_response_slope
end AdS5CFT4.Gauge.TensorMomentum.Static
