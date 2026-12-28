import AdS5CFT4.Perturbative.GiantFTermChart

/-! Genuine Gaussian scaling for the local, regular saddle of the
strong-coupling mirror Boltzmann factor exp(-T sqrt(1+q²)).
The cutoff is fixed in actual real q, not a shrinking Gaussian chart.
No contour contribution near the log-cut is included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantFTerm
open Real Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def localDensity(H:ℝ→ℝ)(r T q:ℝ):ℝ:=
 if |q|≤r then H q*exp (-T*R q) else 0

def scaledDensity(H:ℝ→ℝ)(r T y:ℝ):ℝ:=
 if |y/sqrt T|≤r then H (y/sqrt T)*exp (-y^2/(R (y/sqrt T)+1)) else 0

theorem R_continuous:Continuous R:=by unfold R;fun_prop

theorem exponent_exact(T y:ℝ)(P:0<T):
    T*(R (y/sqrt T)-1)=y^2/(R (y/sqrt T)+1):=by
  have A:=R_sq (y/sqrt T)
  have B:0<R (y/sqrt T)+1:=by positivity [R_pos (y/sqrt T)]
  apply (eq_div_iff B.ne').2
  calc
    _=T*(R (y/sqrt T)^2-1):=by ring
    _=T*(y/sqrt T)^2:=by rw [A];ring
    _=y^2:=by rw [div_pow,Real.sq_sqrt P.le];field_simp [P.ne']

theorem physical_rescaling(H:ℝ→ℝ)(r T:ℝ)(P:0<T):
    (∫y:ℝ, scaledDensity H r T y)=
      sqrt T*exp T*(∫q:ℝ,localDensity H r T q):=by
  have F:∀y:ℝ,scaledDensity H r T y=exp T*localDensity H r T (y/sqrt T):=by
    intro y
    unfold scaledDensity localDensity
    split_ifs
    · rw [mul_comm (exp T),mul_assoc,←Real.exp_add]
      congr 2
      have E:=exponent_exact T y P
      rw [neg_div,←E];ring
    · ring
  simp_rw [F]
  rw [integral_const_mul]
  simp_rw [div_eq_mul_inv]
  rw [Measure.integral_comp_inv_mul_right,smul_eq_mul,abs_of_nonneg (sqrt_nonneg T)]
  ring

theorem scaled_meas(H:ℝ→ℝ)(M:Measurable H)(r T:ℝ):Measurable (scaledDensity H r T):=by
  unfold scaledDensity
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (M.comp (by fun_prop) |>.mul (by unfold R;fun_prop)) measurable_const

theorem scaled_bound(H:ℝ→ℝ)(r M T y:ℝ)(B:∀q:ℝ,|q|≤r→|H q|≤M)(M0:0≤M):
    ‖scaledDensity H r T y‖≤M*exp (-(R r+1)⁻¹*y^2):=by
  unfold scaledDensity
  split_ifs with Q
  · have P:R (y/sqrt T)≤R r:=by
      unfold R
      apply Real.sqrt_le_sqrt
      have E:0≤r:=le_trans (abs_nonneg _) Q
      have L:(y/sqrt T)^2≤r^2:=by
        calc _=|y/sqrt T|^2:=(sq_abs _).symm
             _≤_:=pow_le_pow_left₀ (abs_nonneg _) Q 2
      linarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul (B _ Q) _ (exp_nonneg _) M0
    apply exp_le_exp.mpr
    rw [neg_mul,neg_div,neg_le_neg_iff,←div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity [R_pos (y/sqrt T)]) (by linarith)
  · simp
    positivity

theorem scaled_point(H:ℝ→ℝ)(C:ContinuousAt H 0)(r:ℝ)(P:0<r)(y:ℝ):
    Tendsto (fun T:ℝ=>scaledDensity H r T y) atTop (𝓝 (H 0*exp (-(1/2:ℝ)*y^2))):=by
  have Q:Tendsto (fun T:ℝ=>y/sqrt T) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul y)
  have A:Tendsto (fun T:ℝ=>|y/sqrt T|) atTop (𝓝 0):=by simpa [Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp Q)
  have E:∀ᶠ T:ℝ in atTop,|y/sqrt T|≤r:=
    (A.eventually_lt tendsto_const_nhds P).mono fun _ h=>h.le
  have F:ContinuousAt (fun q:ℝ=>H q*exp (-y^2/(R q+1))) 0:=by
    apply C.mul
    apply Real.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (R_continuous.continuousAt.add continuousAt_const)
      (show R 0+1≠0 by positivity [R_pos 0])
  have L:=F.tendsto.comp Q
  have V:H 0*exp (-y^2/(R 0+1))=H 0*exp (-(1/2:ℝ)*y^2):=by
    norm_num [R]
    congr 2
    ring <;> exact Or.inl True.intro
  rw [V] at L
  apply L.congr'
  filter_upwards [E] with T Ht
  simp [scaledDensity,Ht,Function.comp_def]

theorem actual_gaussian_limit(H:ℝ→ℝ)(C:ContinuousAt H 0)(M:Measurable H)
    (r B:ℝ)(P:0<r)(B0:0≤B)(bound:∀q:ℝ, |q|≤r→|H q|≤B):
    Tendsto (fun T:ℝ=>sqrt T*exp T*(∫q:ℝ,localDensity H r T q))
      atTop (𝓝 (H 0*sqrt (2*Real.pi))):=by
  have D:Tendsto (fun T:ℝ=>∫y:ℝ,scaledDensity H r T y) atTop
    (𝓝 (∫y:ℝ,H 0*exp (-(1/2:ℝ)*y^2))) :=by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y=>B*exp (-(R r+1)⁻¹*y^2))
      (Eventually.of_forall fun T=>(scaled_meas H M r T).aestronglyMeasurable)
      ?_ ((integrable_exp_neg_mul_sq (by positivity [R_pos r] :0<(R r+1)⁻¹)).const_mul B) ?_
    · exact Eventually.of_forall fun T=>Eventually.of_forall fun y=>scaled_bound H r B T y bound B0
    · exact Eventually.of_forall fun y=>scaled_point H C r P y
  rw [integral_const_mul,integral_gaussian,show Real.pi/(1/2:ℝ)=2*Real.pi by ring] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T Ht
  exact physical_rescaling H r T Ht

#print axioms actual_gaussian_limit
end AdS5CFT4.Perturbative.GiantFTerm
