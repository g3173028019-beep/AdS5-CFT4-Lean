import AdS5CFT4.Localization.WilsonFiniteLengthAngleScale
/-! The true θ boundary-layer limit on the whole half-line.
Uniform Cauchy density control, including far from the turn. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def angleLimitRow(a w:ℝ):ℝ:=1/((a+w^2)*Real.sqrt (2*a-1+w^2))

lemma angle_bound {e a:ℝ}(V:Valid e a)(w:ℝ):
    ‖angleRow e a w‖≤(1+w^2)⁻¹:=by
  have A:0<a+w^2:=by positivity [a_pos V]
  have T:0<angleT e a+w^2:=by nlinarith [angleT_ge V,sq_nonneg w]
  have Q:1+e*w^2≤angleT e a+w^2:=by
    nlinarith [angleT_ge V,mul_nonneg (sub_nonneg.mpr (e_lt V).le) (sq_nonneg w)]
  have R:0<Real.sqrt (angleT e a+w^2):=Real.sqrt_pos.2 T
  have H:Real.sqrt (1+e*w^2)≤Real.sqrt (angleT e a+w^2):=Real.sqrt_le_sqrt Q
  unfold angleRow
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _≤Real.sqrt (angleT e a+w^2)/((a+w^2)*Real.sqrt (angleT e a+w^2)):=div_le_div_of_nonneg_right H (by positivity)
    _=1/(a+w^2):=by field_simp [A.ne',R.ne']
    _≤(1+w^2)⁻¹:=by
      rw [←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [V.1])

lemma angle_point{a:ℝ}(A:1≤a)(w:ℝ):
    Tendsto (fun e=>angleRow e a w) posZero (𝓝 (angleLimitRow a w)):=by
  have H:ContinuousAt (fun e:ℝ=>angleT e a) 0:=by
    unfold angleT
    exact continuousAt_const.div ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt) (show 1+0*(a-1)≠0 by norm_num)
  have C:ContinuousAt (fun e:ℝ=>Real.sqrt (1+e*w^2)) 0:=(Real.continuous_sqrt.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousAt
  have D:ContinuousAt (fun e:ℝ=>Real.sqrt (angleT e a+w^2)) 0:=
    Real.continuous_sqrt.continuousAt.comp (H.add continuousAt_const)
  have T:0<2*a-1+w^2:=by nlinarith [A,sq_nonneg w]
  have B:0<a+w^2:=by nlinarith [A,sq_nonneg w]
  have J:angleT 0 a=2*a-1:=by simp [angleT]
  have R:0<Real.sqrt (angleT 0 a+w^2):=by rw [J];exact Real.sqrt_pos.2 T
  have F:ContinuousAt (fun e:ℝ=>angleRow e a w) 0:=
    C.div (continuousAt_const.mul D) (mul_pos B R).ne'
  have U:Tendsto (fun e=>angleRow e a w) posZero (𝓝 (angleRow 0 a w)):=F.tendsto.mono_left nhdsWithin_le_nhds
  simpa [angleRow,angleLimitRow,J] using U

lemma angleRow_meas(e a:ℝ):Measurable (angleRow e a):=by unfold angleRow;fun_prop
lemma angleLimit_meas(a:ℝ):Measurable (angleLimitRow a):=by unfold angleLimitRow;fun_prop

lemma angleLimit_int{a:ℝ}(A:1≤a):IntegrableOn (angleLimitRow a) (Ioi (0:ℝ)):=by
  have H:IntegrableOn (fun w:ℝ=>(1+w^2)⁻¹) (Ioi (0:ℝ)):=integrable_inv_one_add_sq.integrableOn
  apply H.mono' (angleLimit_meas a).aestronglyMeasurable
  exact Eventually.of_forall (fun w=>by
    have B:0<a+w^2:=by nlinarith [A,sq_nonneg w]
    have T:1≤Real.sqrt (2*a-1+w^2):=by
      calc (1:ℝ)=Real.sqrt 1:=by simp
           _≤_:=Real.sqrt_le_sqrt (by nlinarith [A,sq_nonneg w])
    unfold angleLimitRow
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc _≤1/(a+w^2):=div_le_div_of_nonneg_left (by norm_num) B (by nlinarith [mul_nonneg B.le (sub_nonneg.mpr T)])
         _≤_:=by rw [←one_div];exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

theorem angle_integral_limit{a:ℝ}(A:1≤a):
    Tendsto (fun e=>∫w in Ioi (0:ℝ),angleRow e a w) posZero (𝓝 (∫w in Ioi (0:ℝ),angleLimitRow a w)):=by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun w:ℝ=>(1+w^2)⁻¹)
  · exact Eventually.of_forall (fun e=>(angleRow_meas e a).aestronglyMeasurable)
  · filter_upwards [valid_eventual A] with e V
    exact Eventually.of_forall (fun w=>angle_bound V w)
  · exact integrable_inv_one_add_sq.integrableOn
  · exact Eventually.of_forall (fun w=>angle_point A w)

theorem theta_integral_limit{a:ℝ}(A:1≤a):
    Tendsto (fun e=>tHalf e a) posZero (𝓝 (Real.sqrt (a*(a-1))*∫w in Ioi (0:ℝ),angleLimitRow a w)):=by
  have C:Tendsto (fun _:ℝ=>Real.sqrt (a*(a-1))) posZero (𝓝 (Real.sqrt (a*(a-1)))):=tendsto_const_nhds
  have H:=(C.div (P_limit a) (by norm_num : (1:ℝ)≠0)).mul (angle_integral_limit A)
  simp only [div_one] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  exact (theta_scale V).symm

#print axioms theta_integral_limit
end AdS5CFT4.Localization.WilsonFiniteLength
