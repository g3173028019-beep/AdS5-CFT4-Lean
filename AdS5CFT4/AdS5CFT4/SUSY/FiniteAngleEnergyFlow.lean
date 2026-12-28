import AdS5CFT4.SUSY.DetectorBetaReadout

/-! # Finite-angle N=4 energy-energy correlator, weak box vs tree gravity
The weak primitive is fixed at log-odds −∞ by an actual L¹ bound;
the strong result is angle independent. For 0<z<1 with z=(1−cosχ)/2,
EEC(χ)=F(z)/(4z²(1−z)). The tree/Born delta contacts at coincident or
back-to-back detectors are not determined by finite-angle evaluation.
No fixed-coupling Wightman reconstruction is assumed proved. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open BetaContour

theorem k_cont:Continuous k:=by unfold k freq;fun_prop
theorem T_cont (v:ℝ):Continuous (fun t↦T t v):=by unfold T k freq;fun_prop
theorem inv_bound (t:ℝ):(1/2:ℝ)≤‖k t‖:=by
  rw [←k_re t];exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem r_bound (v t:ℝ):‖resp v t‖≤(2*exp (v/2))*‖beta t‖:=by
  unfold resp slope;rw [norm_div,norm_mul,Tnorm]
  apply (div_le_iff₀ (norm_pos_iff.mpr (k_ne t))).mpr
  nlinarith only [mul_nonneg (mul_nonneg (exp_pos (v/2)).le (norm_nonneg (beta t))) (sub_nonneg.mpr (inv_bound t))]

theorem c_resp (v:ℝ):Continuous (resp v):=by
  unfold resp slope;exact (beta_cont.mul (T_cont v)).div k_cont k_ne

theorem resp_int (v:ℝ):Integrable (resp v):=
  (beta_int.norm.const_mul (2*exp (v/2))).mono' (c_resp v).aestronglyMeasurable (Eventually.of_forall (r_bound v))

theorem weak_deriv (v:ℝ):HasDerivAt weakF ((sigmoid v:ℝ):ℂ) v:=by
  rw [←first_beta]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=resp) (F':=slope)
    (bound:=fun t↦exp ((v+1)/2)*‖beta t‖) (Icc_mem_nhds (show v-1<v by linarith) (show v<v+1 by linarith))
    (Eventually.of_forall fun u↦(c_resp u).aestronglyMeasurable) (resp_int v)
    (beta_cont.mul (T_cont v)).aestronglyMeasurable _ (beta_int.norm.const_mul _) _).2
  · filter_upwards with t;intro u hu;unfold slope;rw [norm_mul,Tnorm]
    rw [mul_comm];exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hu.2])) (norm_nonneg _)
  · filter_upwards with t;intro u _
    have D:=(((hasDerivAt_id (u:ℂ)).const_mul (k t)).cexp).comp_ofReal
    apply (((D.const_mul (beta t)).div_const (k t))).congr_deriv
    unfold slope T;dsimp;field_simp [k_ne t] <;>ring

theorem weak_small:Tendsto weakF atBot (𝓝 0):=by
  have B (v:ℝ):‖weakF v‖≤(2*exp (v/2))*(∫t:ℝ,‖beta t‖):=by
    unfold weakF;rw [←integral_const_mul]
    exact norm_integral_le_of_norm_le (beta_int.norm.const_mul _) (Eventually.of_forall (r_bound v))
  have T:Tendsto (fun v:ℝ↦exp (v/2)) atBot (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : 0<(2:ℝ)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _↦norm_nonneg _) B (by simpa using (T.const_mul 2).mul_const (∫t:ℝ,‖beta t‖))

theorem weak_closed (v:ℝ):det weak v=(log (1+exp v):ℂ):=by
  rw [weak_from]
  let P (x:ℝ):ℂ:=(log (1+exp x):ℝ)
  have D (x:ℝ):HasDerivAt P ((sigmoid x:ℝ):ℂ) x:=by
    apply (((Real.hasDerivAt_exp x).const_add 1).log (by positivity)).ofReal_comp.congr_deriv
    unfold sigmoid;rw [Real.exp_neg];push_cast;field_simp [(exp_pos x).ne'] <;>ring
  have Z (x:ℝ):HasDerivAt (fun y↦weakF y-P y) 0 x:=by simpa only [sub_self] using (weak_deriv x).fun_sub (D x)
  have F:=is_const_of_deriv_eq_zero (fun x↦(Z x).differentiableAt) (fun x↦(Z x).deriv)
  have L:Tendsto P atBot (𝓝 0):=by
    have U:Tendsto (fun x:ℝ↦1+exp x) atBot (𝓝 1):=by simpa using tendsto_exp_atBot.const_add 1
    have T:=(Real.continuousAt_log (x:=1) one_ne_zero).tendsto.comp U
    simpa [P,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp T
  have V:=weak_small.sub L;rw [sub_zero] at V
  have C:Tendsto (fun x:ℝ↦weakF x-P x) atBot (𝓝 (weakF v-P v)):=by
    apply tendsto_const_nhds.congr;intro x;exact F v x
  have E:=tendsto_nhds_unique C V;exact sub_eq_zero.mp E

def logodds (z:ℝ):=log (z/(1-z))
def eec (M:ℂ→ℂ→ℂ)(z:ℝ):=det M (logodds z)/(4*(z:ℂ)^2*(1-z))
theorem calorimeters {z:ℝ}(p:0<z)(h:z<1):
    eec weak z= -(log (1-z):ℂ)/(4*(z:ℂ)^2*(1-z)) ∧ eec sg z=1/2:=by
  have V:0<1-z:=sub_pos.mpr h
  have E:exp (logodds z)=z/(1-z):=exp_log (div_pos p V)
  have S:sigmoid (logodds z)=z:=by rw [sigmoid_def,exp_neg,E];field_simp [p.ne',V.ne'] <;>ring
  have W:log (1+exp (logodds z))= -log (1-z):=by rw [E,show 1+z/(1-z)=(1-z)⁻¹ by field_simp [V.ne'];ring,Real.log_inv]
  unfold eec;rw [weak_closed,W,strong_from,S];push_cast
  refine ⟨rfl,?_⟩;field_simp [Complex.ofReal_ne_zero.mpr p.ne',show 1-(z:ℂ)≠0 by exact_mod_cast V.ne'] <;>ring

#print axioms weak_closed
#print axioms calorimeters
end AdS5CFT4.SUSY.Detector
