import AdS5CFT4.Perturbative.O6DiluteCoshJet

/-! Low-density coefficient from the actual continuum TBA measure.
In particular the cubic term is measured, not assigned by comparison
with free fermions. Source 0805.4194 Eqs. (65),(69),(70). -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainThermo:IsFiniteMeasure (volume:Measure Domain):=⟨by rw [real_domain_volume];norm_num⟩

abbrev rightZero:Filter ℝ:=𝓝[>] (0:ℝ)

def extend(f:H)(x:ℝ):ℝ:=if h:x∈Domain then f ⟨x,h⟩ else 0

theorem actual_interval_rescale(f:H){B:ℝ}(P:0<B):
    (∫q in -B..B,extend f (q/B))=B*∫x:Domain,f x:=by
  rw [intervalIntegral.integral_comp_div _ P.ne']
  rw [show -B/B=-1 by rw [neg_div,div_self P.ne'],div_self P.ne']
  rw [smul_eq_mul,intervalIntegral.integral_of_le (by norm_num),←integral_Icc_eq_integral_Ioc]
  rw [←integral_subtype measurableSet_Icc]
  simp [extend]

def rho(m B:ℝ):ℝ:=B/(2*Real.pi)*∫x:Domain,state m B x
def energy(m B:ℝ):ℝ:=m*B/(2*Real.pi)*∫x:Domain,state m B x*cosh (B*(x:ℝ))

theorem state_point(m:ℝ)(x:Domain):
    Tendsto (fun B:ℝ=>state m B x) rightZero (𝓝 m):=by
  simpa [base,Function.comp_def] using ((continuous_eval_const x).tendsto (base m)).comp
    ((uniform_dilute m).mono_left nhdsWithin_le_nhds)

theorem state_bounded(m:ℝ):∀ᶠ B:ℝ in rightZero, ∀x:Domain,|state m B x|≤|m| + 1:=by
  have E:=((uniform_dilute m).mono_left nhdsWithin_le_nhds :Tendsto (state m) rightZero (𝓝 (base m)))
  rw [tendsto_iff_norm_sub_tendsto_zero] at E
  have F:∀ᶠ B:ℝ in rightZero,‖state m B-base m‖<1:=
    E.eventually_lt tendsto_const_nhds (by norm_num)
  filter_upwards [F] with B Bp x
  have W:=ContinuousMap.norm_coe_le_norm (state m B-base m) x
  change ‖state m B x-m‖≤‖state m B-base m‖ at W
  rw [Real.norm_eq_abs] at W
  calc |state m B x| ≤ |state m B x-m| + |m| := by
        simpa only [sub_add_cancel] using abs_add_le (state m B x-m) m
       _≤_:=by linarith

theorem positive_state {m:ℝ}(P:0 < m):∀ᶠ B:ℝ in rightZero,∀x:Domain,0 < state m B x:=by
  have E:=((uniform_dilute m).mono_left nhdsWithin_le_nhds :Tendsto (state m) rightZero (𝓝 (base m)))
  rw [tendsto_iff_norm_sub_tendsto_zero] at E
  have F:∀ᶠ B:ℝ in rightZero,‖state m B-base m‖ < m/2:=
    E.eventually_lt tendsto_const_nhds (by positivity)
  filter_upwards [F] with B Bp x
  have W:=ContinuousMap.norm_coe_le_norm (state m B-base m) x
  change ‖state m B x-m‖≤‖state m B-base m‖ at W
  rw [Real.norm_eq_abs] at W
  have K:= (abs_le.mp W).1
  linarith

theorem rho_limit(m:ℝ):
    Tendsto (fun B:ℝ=>rho m B/B) rightZero (𝓝 (m/Real.pi)):=by
  have E:Tendsto (fun B:ℝ=>∫x:Domain,state m B x) rightZero
      (𝓝 (∫_:Domain,m)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun _:Domain=>|m| + 1)
      (Eventually.of_forall fun B=>(state m B).continuous.aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ (state_point m))
    filter_upwards [state_bounded m] with B H
    exact ae_of_all _ (fun x=>by simpa [Real.norm_eq_abs] using H x)
  rw [integral_const,smul_eq_mul,domain_mass] at E
  have H:=E.const_mul (1/(2*Real.pi))
  rw [show 1/(2*Real.pi)*(2*m)=m/Real.pi by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with B P
  unfold rho
  field_simp [ne_of_gt (show 0<B from P),Real.pi_ne_zero] <;>ring

theorem second_moment:(∫x:Domain,(x:ℝ)^2)=2/3:=by
  rw [integral_subtype measurableSet_Icc (fun x:ℝ=>x^2),integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num: (-1:ℝ)≤1),integral_pow]
  norm_num

theorem excess_limit(m:ℝ):
    Tendsto (fun B:ℝ=>(energy m B-m*rho m B)/B^3) rightZero
      (𝓝 (m^2/(6*Real.pi))):=by
  have E:Tendsto (fun B:ℝ=>∫x:Domain,state m B x*excessWeight B x) rightZero
    (𝓝 (∫x:Domain,m*((x:ℝ)^2/2))) :=by
    refine tendsto_integral_filter_of_dominated_convergence (fun _:Domain=>|m| + 1) ?_ ?_
      (integrable_const _) (ae_of_all _ (fun x=>(state_point m x).mul (excess_point x)))
    · apply Eventually.of_forall
      intro B
      apply Continuous.aestronglyMeasurable
      exact (state m B).continuous.mul (by unfold excessWeight;fun_prop)
    · filter_upwards [state_bounded m,uniform_excess_bound] with B H W
      exact ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (W x)).trans (H x))
  simp_rw [show ∀x:Domain,m*((x:ℝ)^2/2)=m/2*(x:ℝ)^2 from fun x=>by ring] at E
  rw [integral_const_mul,second_moment] at E
  have H:=E.const_mul (m/(2*Real.pi))
  rw [show m/(2*Real.pi)*(m/2*(2/3))=m^2/(6*Real.pi) by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with B P
  change m/(2*Real.pi)*(∫x:Domain,state m B x*excessWeight B x)=_
  unfold rho energy excessWeight
  have J:Integrable (fun x:Domain=>state m B x*cosh (B*(x:ℝ))):=
    ((state m B).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have K:Integrable (fun x:Domain=>state m B x):=
    (state m B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [show ∀x:Domain,state m B x*((cosh (B*(x:ℝ))-1)/B^2)=
    (state m B x*cosh (B*(x:ℝ))-state m B x)/B^2 from fun x=>by ring]
  rw [integral_div,integral_sub J K]
  field_simp [ne_of_gt (show 0<B from P),Real.pi_ne_zero] <;>ring

theorem actual_dilute_cubic {m:ℝ}(P:0 < m):
    Tendsto (fun B:ℝ=>(energy m B-m*rho m B)/(rho m B)^3) rightZero
      (𝓝 (Real.pi^2/(6*m))):=by
  have N:m/Real.pi≠0:=by positivity
  have E:=(excess_limit m).div ((rho_limit m).pow 3) (pow_ne_zero _ N)
  rw [show (m^2/(6*Real.pi))/(m/Real.pi)^3=Real.pi^2/(6*m) by
    field_simp [P.ne',Real.pi_ne_zero] <;>ring] at E
  have V:∀ᶠ B:ℝ in rightZero,0 < rho m B/B:=
    (rho_limit m).eventually_const_lt (by positivity)
  apply E.congr'
  filter_upwards [V,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with B V P
  have R:rho m B≠0:=by intro Z;rw [Z,zero_div] at V;exact (lt_irrefl _) V
  change ((energy m B-m*rho m B)/B^3)/(rho m B/B)^3=_ 
  field_simp [R,ne_of_gt (show 0<B from P)] <;>ring

/-- Source (70) and (81): ε+j=2E, j=2ρ are the strong FRS-to-O6
identification, not an all-g or arbitrary-j derivation. -/
theorem strong_scaling_cubic {m:ℝ}(P:0 < m):
    Tendsto (fun B:ℝ=>((2*energy m B-2*rho m B)-(m-1)*(2*rho m B))/(2*rho m B)^3)
      rightZero (𝓝 (Real.pi^2/(24*m))):=by
  have H:=(actual_dilute_cubic P).div_const 4
  rw [show (Real.pi^2/(6*m))/4=Real.pi^2/(24*m) by ring] at H
  apply H.congr'
  filter_upwards [(rho_limit m).eventually_const_lt (show 0 < m/Real.pi by positivity)] with B Bp
  have R:rho m B≠0:=by intro Z;rw [Z,zero_div] at Bp;exact (lt_irrefl _) Bp
  field_simp [R] <;>ring

#print axioms strong_scaling_cubic
#print axioms actual_interval_rescale
#print axioms actual_dilute_cubic
end AdS5CFT4.Perturbative.O6Dilute
