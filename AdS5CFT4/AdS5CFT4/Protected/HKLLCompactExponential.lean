import AdS5CFT4.Protected.HKLLCompactMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Entire plane-wave smearing integral: each term is truly
integrable and all derivatives are justified by the compact
weighted-ball measure. No analyticity of a general CFT
operator-valued distribution is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open MeasureTheory Set Filter Complex Real
open scoped BigOperators Topology

def rawM(d:ℝ)(v:V4)(n:ℕ):ℂ:=compactMoment d n (fun x=>vField v x^n)
def waveTerm(d:ℝ)(v:V4)(z:ℂ)(j n:ℕ)(x:T):ℂ:=
  vField v x^j * (z*vField v x)^n/(n.factorial:ℂ) * (volumeWeight d x:ℂ)
def waveDef(d:ℝ)(v:V4)(j:ℕ)(z:ℂ):ℂ:=
  ∫x:T,vField v x^j*Complex.exp (z*vField v x)*(volumeWeight d x:ℂ)
lemma v_meas(v:V4):Measurable (vField v):=by
  unfold vField bilinear xy
  fun_prop
lemma term_meas(d:ℝ)(v:V4)(z:ℂ)(j n:ℕ):Measurable (waveTerm d v z j n):=by
  unfold waveTerm
  exact (((v_meas v).pow_const j).mul ((measurable_const.mul (v_meas v)).pow_const n)).div_const _ |>.mul
    (Complex.continuous_ofReal.measurable.comp (weight_meas d))
lemma term_bound(d:ℝ)(v:V4)(z:ℂ)(j n:ℕ)(x:T):
    ‖waveTerm d v z j n x‖≤vBound v^j*((‖z‖*vBound v)^n/(n.factorial:ℝ))*volumeWeight d x:=by
  have W:=weight_nonneg d x
  by_cases H:‖x‖<1
  · have B:‖vField v x‖≤vBound v:=
      (v_bound v x).trans (mul_le_of_le_one_right (v_bound_nonneg v) H.le)
    simp only [waveTerm,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg W]
    simp only [div_eq_mul_inv]
    rw [mul_assoc (‖vField v x‖^j)]
    gcongr
    exact pow_nonneg (v_bound_nonneg v) _
  · simp [waveTerm,volumeWeight,compactRad,H]
lemma term_L1(d:ℝ)(hd:3<d)(v:V4)(z:ℂ)(j n:ℕ):
    Integrable (waveTerm d v z j n):=
  ((weight_integrable d hd).const_mul _).mono' (term_meas d v z j n).aestronglyMeasurable
    (Eventually.of_forall (term_bound d v z j n))
lemma term_integral(d:ℝ)(v:V4)(z:ℂ)(j n:ℕ):
    (∫x:T,waveTerm d v z j n x)=z^n/(n.factorial:ℂ)*rawM d v (j+n):=by
  unfold waveTerm rawM compactMoment
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [volumeWeight,mul_pow,pow_add]
  ring
lemma term_sum(d:ℝ)(hd:3<d)(v:V4)(z:ℂ)(j:ℕ):
    Summable fun n=>∫x:T,‖waveTerm d v z j n x‖:=by
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg fun x=>norm_nonneg _) (fun n=>?_)
    (((Real.summable_pow_div_factorial (‖z‖*vBound v)).mul_left (vBound v^j)).mul_right (∫x:T,volumeWeight d x))
  rw [←integral_const_mul]
  exact integral_mono (term_L1 d hd v z j n).norm ((weight_integrable d hd).const_mul _) (term_bound d v z j n)
theorem actual_exponential_series(d:ℝ)(hd:3<d)(v:V4)(z:ℂ)(j:ℕ):
    HasSum (fun n=>z^n/(n.factorial:ℂ)*rawM d v (j+n)) (waveDef d v j z):=by
  have H:=hasSum_integral_of_summable_integral_norm (term_L1 d hd v z j) (term_sum d hd v z j)
  simp_rw [term_integral] at H
  have E(x:T):∑' n,waveTerm d v z j n x=
      vField v x^j*Complex.exp (z*vField v x)*(volumeWeight d x:ℂ):=by
    have J:=((NormedSpace.expSeries_div_hasSum_exp (z*vField v x)).mul_left (vField v x^j)).mul_right (volumeWeight d x:ℂ)
    rw [←Complex.exp_eq_exp_ℂ] at J
    have K:=J.tsum_eq
    rw [←K]
    apply tsum_congr
    intro n
    unfold waveTerm
    ring
  simpa only [E,waveDef] using H
lemma actual_wave_meas(d:ℝ)(v:V4)(z:ℂ)(j:ℕ):
    Measurable (fun x:T=>vField v x^j*Complex.exp (z*vField v x)*(volumeWeight d x:ℂ)):=by
  exact (((v_meas v).pow_const j).mul (Complex.continuous_exp.measurable.comp (measurable_const.mul (v_meas v)))).mul
    (Complex.continuous_ofReal.measurable.comp (weight_meas d))
lemma exp_bound(d:ℝ)(v:V4)(z:ℂ)(j:ℕ)(R:ℝ)(hz:‖z‖≤R)(x:T):
    ‖vField v x^j*Complex.exp (z*vField v x)*(volumeWeight d x:ℂ)‖≤
      vBound v^j*Real.exp (R*vBound v)*volumeWeight d x:=by
  have W:=weight_nonneg d x
  by_cases H:‖x‖<1
  · have B:‖vField v x‖≤vBound v:=
      (v_bound v x).trans (mul_le_of_le_one_right (v_bound_nonneg v) H.le)
    simp only [norm_mul,norm_pow,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg W]
    have R0:0≤R:=(norm_nonneg _).trans hz
    have V0:=v_bound_nonneg v
    have N: (z*vField v x).re≤R*vBound v:=by
      calc _≤‖z*vField v x‖:=Complex.re_le_norm _
           _≤_:=by rw [norm_mul];gcongr
    gcongr
  · simp [volumeWeight,compactRad,H]
lemma actual_wave_L1(d:ℝ)(hd:3<d)(v:V4)(z:ℂ)(j:ℕ):
    Integrable (fun x:T=>vField v x^j*Complex.exp (z*vField v x)*(volumeWeight d x:ℂ)):=
  ((weight_integrable d hd).const_mul _).mono' (actual_wave_meas d v z j).aestronglyMeasurable
    (Eventually.of_forall (exp_bound d v z j ‖z‖ le_rfl))
theorem actual_wave_deriv(d:ℝ)(hd:3<d)(v:V4)(j:ℕ)(z:ℂ):
    HasDerivAt (waveDef d v j) (waveDef d v (j+1) z) z:=by
  unfold waveDef
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Metric.ball z 1) (bound:=fun x:T=>vBound v^(j+1)*Real.exp ((‖z‖+1)*vBound v)*volumeWeight d x)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun b=>(actual_wave_meas d v b j).aestronglyMeasurable)
    (actual_wave_L1 d hd v z j)
    (actual_wave_meas d v z (j+1)).aestronglyMeasurable
    ?_ ((weight_integrable d hd).const_mul _) ?_).2
  · filter_upwards with x
    intro b hb
    exact exp_bound d v b (j+1) _ (by
      calc ‖b‖≤‖b-z‖+‖z‖:=by rw [add_comm]; exact norm_le_insert' b z
           _≤_:=by rw [←dist_eq_norm]; have := Metric.mem_ball.mp hb;linarith) x
  · filter_upwards with x
    intro b hb
    have L:HasDerivAt (fun t:ℂ=>t*vField v x) (vField v x) b:=by
      simpa only [id_eq,one_mul] using (hasDerivAt_id b).mul_const (vField v x)
    have H:HasDerivAt (fun t:ℂ=>Complex.exp (t*vField v x)) (Complex.exp (b*vField v x)*vField v x) b:=
      (Complex.hasDerivAt_exp _).comp b L
    convert (H.const_mul (vField v x^j)).mul_const (volumeWeight d x:ℂ) using 1
    rw [pow_succ];ring
#print axioms actual_exponential_series
#print axioms actual_wave_deriv
end AdS5CFT4.Protected.HKLL
