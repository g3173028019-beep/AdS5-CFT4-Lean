import AdS5CFT4.Localization.BoundaryMatterWard
/-! Actual weak-coupling endpoint for any continuous positive bounded
weight. Rescale the original Cartan integral before taking the limit;
prove dominated convergence of all fixed normalized quadratic
moments. We will use it both on the electric and dual weights. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

def unitWeight:Weight where
  w:=fun _↦1;cont:=continuous_const;pos:=fun _↦one_pos
  bound:=1;bound_pos:=one_pos;upper:=fun _↦le_rfl
def moment(W:Weight)(b:ℝ)(k:ℕ):ℝ:=(∫x,(X x)^k ∂μ W b)/(μ W b).real univ
def monGauss(k:ℕ)(x:ℝ):ℝ:=exp (-x^2)*(X x)^k
def weakJ(W:Weight)(v:ℝ)(k:ℕ):ℝ:=∫x,monGauss k x*W.w (v*x)

theorem moment_measured(W:Weight)(b:ℝ)(k:ℕ):
    moment W b k=(∫x,density W b x*(X x)^k)/part W b:=by
  unfold moment μ
  rw [show (volume.withDensity fun x↦ENNReal.ofReal (density W b x)).real univ=part W b from mass_real W b]
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal (density W b x))
    (ENNReal.measurable_ofReal.comp (density_cont W b).measurable) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_pos W b _).le,smul_eq_mul]

theorem monGauss_cont(k:ℕ):Continuous (monGauss k):=by unfold monGauss X;fun_prop
theorem monGauss_nonneg(k:ℕ)(x:ℝ):0 ≤ monGauss k x:=by unfold monGauss X;positivity
theorem monGauss_L1(k:ℕ):Integrable (monGauss k):=by
  have A:=integrable_rpow_mul_exp_neg_mul_sq (b:=1) one_pos (s:=((2*k:ℕ):ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _))
  apply A.congr
  filter_upwards with x
  simp only [rpow_natCast,one_mul]
  unfold monGauss X
  rw [pow_mul]
  ring

theorem weakJ_limit(W:Weight)(k:ℕ):
    Tendsto (fun v:ℝ↦weakJ W v k) (𝓝 0) (𝓝 (W.w 0*∫x,monGauss k x)):=by
  have T:=tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=𝓝 (0:ℝ))
    (F:=fun v x↦monGauss k x*W.w (v*x)) (f:=fun x↦monGauss k x*W.w 0)
    (fun x↦monGauss k x*W.bound)
    (Eventually.of_forall (fun v↦((monGauss_cont k).mul (W.cont.comp (by fun_prop))).aestronglyMeasurable))
    ?_ ((monGauss_L1 k).mul_const _) ?_
  · rw [integral_mul_const,mul_comm] at T
    exact T
  · exact Eventually.of_forall (fun v↦Eventually.of_forall (fun x↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (monGauss_nonneg k x) (W.pos _).le)]
      exact mul_le_mul_of_nonneg_left (W.upper _) (monGauss_nonneg k x)))
  · exact Eventually.of_forall (fun x↦by
      have V:Tendsto (fun v:ℝ↦v*x) (𝓝 0) (𝓝 0):=by simpa using (show Tendsto (fun v:ℝ↦v) (𝓝 0) (𝓝 0) from tendsto_id).mul_const x
      exact ((W.cont.continuousAt.tendsto.comp V).const_mul (monGauss k x)))

theorem weakJ_zero_pos(W:Weight)(v:ℝ):0<weakJ W v 0:=by
  have C:Continuous (fun x↦monGauss 0 x*W.w (v*x)):=(monGauss_cont _).mul (W.cont.comp (by fun_prop))
  have I:Integrable (fun x↦monGauss 0 x*W.w (v*x)):=by
    apply ((monGauss_L1 0).mul_const W.bound).mono' C.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (monGauss_nonneg _ _) (W.pos _).le)]
    exact mul_le_mul_of_nonneg_left (W.upper _) (monGauss_nonneg _ _)
  unfold weakJ
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=(0:ℝ)) C I (fun x↦mul_nonneg (monGauss_nonneg _ _) (W.pos _).le)
  simp [monGauss,X,(W.pos 0).ne']

theorem weak_scale{v:ℝ}(V:0<v)(W:Weight)(k:ℕ):
    (∫x,density W ((v^2)⁻¹) x*(X x)^k)=v^(2*k+1)*weakJ W v k:=by
  let f:=fun x:ℝ↦density W ((v^2)⁻¹) x*(X x)^k
  have E(x:ℝ):f (v*x)=v^(2*k)*(monGauss k x*W.w (v*x)):=by
    unfold f density monGauss X
    rw [show -(v^2)⁻¹*(v*x)^2= -x^2 by field_simp [V.ne'] <;> ring]
    simp only [mul_pow,←pow_mul]
    ring
  have T:=Measure.integral_comp_mul_left f v
  simp_rw [E,integral_const_mul,abs_of_pos (inv_pos.mpr V),smul_eq_mul] at T
  unfold weakJ
  change ∫x,f x=_
  rw [pow_succ]
  have A:=congrArg (fun z:ℝ↦v*z) T.symm
  simp only [←mul_assoc,mul_inv_cancel₀ V.ne',one_mul] at A
  simpa [mul_assoc,mul_left_comm,mul_comm] using A

theorem weak_ratio_exact{v:ℝ}(V:0<v)(W:Weight)(k:ℕ):
    ((v^2)⁻¹)^k*moment W ((v^2)⁻¹) k=weakJ W v k/weakJ W v 0:=by
  rw [moment_measured,weak_scale V]
  have E:part W ((v^2)⁻¹)=v*weakJ W v 0:=by
    simpa [part] using weak_scale V W 0
  rw [E,inv_pow,←pow_mul,pow_succ]
  field_simp [V.ne',(weakJ_zero_pos W v).ne'] <;> ring

theorem weak_moment_limit(W:Weight)(k:ℕ):
    Tendsto (fun v:ℝ↦((v^2)⁻¹)^k*moment W ((v^2)⁻¹) k) (𝓝[>] 0)
      (𝓝 (moment unitWeight 1 k)):=by
  have I:0<∫x,monGauss 0 x:=by simpa [weakJ,unitWeight] using weakJ_zero_pos unitWeight 0
  have H:moment unitWeight 1 k=(∫x,monGauss k x)/(∫x,monGauss 0 x):=by
    rw [moment_measured];simp [monGauss,unitWeight,density,part]
  have T:=(weakJ_limit W k).div (weakJ_limit W 0) (mul_ne_zero (W.pos 0).ne' I.ne')
  rw [mul_div_mul_left _ _ (W.pos 0).ne',←H] at T
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with v V
  exact (weak_ratio_exact V W k).symm

theorem unit_F(s:ℝ):F unitWeight s=log (4*π^2)/4-log π/2-s/4:=by
  unfold F part density unitWeight
  simp only [mul_one]
  rw [integral_gaussian,log_sqrt (by positivity [β_pos s] : 0≤π/β s),log_div pi_ne_zero (β_pos s).ne',β_log]
  ring
theorem unit_mean:mean unitWeight 1=1/2:=by
  let s:=log (4*π^2)
  have B:β s=1:=by unfold β s;rw [exp_neg,exp_log (by positivity)];field_simp [pi_ne_zero]
  have H:=actual_F1 unitWeight s
  rw [show F unitWeight=fun y↦log (4*π^2)/4-log π/2-y/4 from funext unit_F] at H
  have D:HasDerivAt (fun y:ℝ↦log (4*π^2)/4-log π/2-y/4) (-1/4) s:=by
    convert (hasDerivAt_const s (log (4*π^2)/4-log π/2)).fun_sub ((hasDerivAt_id' s).div_const 4) using 1
    ring
  rw [D.deriv] at H
  unfold F1 at H;rw [B] at H;linarith
theorem unit_variance:variance unitWeight 1=1/2:=by
  let s:=log (4*π^2)
  have B:β s=1:=by unfold β s;rw [exp_neg,exp_log (by positivity)];field_simp [pi_ne_zero]
  have H:=actual_F2 unitWeight s
  rw [show F unitWeight=fun y↦log (4*π^2)/4-log π/2-y/4 from funext unit_F] at H
  rw [iteratedDeriv_succ (n:=1),iteratedDeriv_one] at H
  have D:deriv (fun y:ℝ↦log (4*π^2)/4-log π/2-y/4)=fun _↦ -1/4:=by
    funext y
    have E:HasDerivAt (fun y:ℝ↦log (4*π^2)/4-log π/2-y/4) (-1/4) y:=by
      convert (hasDerivAt_const y (log (4*π^2)/4-log π/2)).fun_sub ((hasDerivAt_id' y).div_const 4) using 1
      ring
    exact E.deriv
  rw [D,deriv_const] at H
  unfold F2 at H;rw [B,unit_mean] at H;norm_num at H
  linarith
theorem unit_moment2:moment unitWeight 1 2=3/4:=by
  have H:=unit_variance
  change moment unitWeight 1 2-(mean unitWeight 1)^2=1/2 at H
  rw [unit_mean] at H;linarith
theorem unit_moment1:moment unitWeight 1 1=1/2:=by simpa [moment,mean] using unit_mean

#print axioms weak_moment_limit
#print axioms unit_moment1
#print axioms unit_moment2
end AdS5CFT4.Localization.BoundaryMatter
