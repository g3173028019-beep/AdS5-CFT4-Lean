import AdS5CFT4.Perturbative.BESHLThermal

/-! Actual strong subleading difference without nonuniform
Bose Taylor expansion. The derivative identity of the
ordinary Bessel mode gives c₂₃(g)−g exactly as the integral
of j1Scaled² against the smooth bounded thermal derivative.
The global Cauchy-type square bound supplies genuine DCT.
The remaining squared Fourier norm is evaluated separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set MeasureTheory Filter
open scoped Topology

def j1Sq(x:ℝ):ℝ:=j1Scaled x^2

theorem j1Sq_cont:Continuous j1Sq:=continuous_j1.pow 2

theorem j1Sq_even(x:ℝ):j1Sq (-x)=j1Sq x:=by
  unfold j1Sq j1Scaled rawJ
  simp_rw [show ∀θ:ℝ,2*(-x)*cos θ= -(2*x*cos θ) by intro θ;ring,cos_neg]

theorem j1Sq_global(x:ℝ):j1Sq x≤2/(1+x^2):=by
  have A:=j1_bound x
  have B:=bessel1_raw_bound x
  rw [bessel1_poisson,abs_mul] at B
  have U:|j1Scaled x|^2≤1:=by
    exact (pow_le_pow_left₀ (abs_nonneg _) A 2).trans_eq (by norm_num)
  have V:(|x| * |j1Scaled x|)^2≤1:=by
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) B 2).trans_eq (by norm_num)
  rw [sq_abs] at U
  rw [mul_pow,sq_abs,sq_abs] at V
  apply (le_div_iff₀ (by positivity:0 < 1+x^2)).mpr
  unfold j1Sq
  linarith [show j1Scaled x^2*(1+x^2)=j1Scaled x^2+x^2*j1Scaled x^2 by ring]

theorem j1Sq_L1:Integrable j1Sq:=by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' j1Sq_cont.aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←div_eq_mul_inv]
    exact j1Sq_global x)

def hlDiffDensity(g x:ℝ):ℝ:=classicalDensity x*(hlThermal (x/g)-1)
def hlSubDensity(g x:ℝ):ℝ:=j1Sq x*hlJet (x/g)

theorem hlDiff_cont(g:ℝ):Continuous (hlDiffDensity g):=
  classicalDensity_cont.mul
    (((continuous_iff_continuousAt.mpr fun t=>(hl_deriv t).continuousAt).comp (continuous_id.div_const g)).sub continuous_const)

theorem hlSub_cont(g:ℝ):Continuous (hlSubDensity g):=j1Sq_cont.mul (hl_jet_cont.comp (continuous_id.div_const g))

theorem hlDiff_L1 {g:ℝ}(G:0< g):IntegrableOn (hlDiffDensity g) (Ioi (0:ℝ)):=by
  apply classicalDensity_L1.norm.mono' (hlDiff_cont g).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  have P:0< x/g:=div_pos X G
  have H:=thermal_factor_bound P
  have Q:|hlThermal (x/g)-1|≤1:=by rw [hl_eq_bose P];exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  unfold hlDiffDensity
  rw [norm_mul,Real.norm_eq_abs (hlThermal _-1)]
  exact (mul_le_mul_of_nonneg_left Q (norm_nonneg _)).trans_eq (mul_one _)

theorem hlSub_L1 {g:ℝ}(G:0< g):IntegrableOn (hlSubDensity g) (Ioi (0:ℝ)):=by
  apply j1Sq_L1.norm.integrableOn.mono' (hlSub_cont g).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  unfold hlSubDensity
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hl_jet_bound (div_nonneg X.le G.le)) (norm_nonneg _)).trans_eq (mul_one _)

def hlBoundary(g x:ℝ):ℝ:=j1Sq x*(hlThermal (x/g)-1)

theorem hlBoundary_der {g:ℝ}(G:0< g)(x:ℝ):
    HasDerivAt (hlBoundary g) (-4*hlDiffDensity g x+hlSubDensity g x/g) x:=by
  have A:HasDerivAt j1Sq (-4*classicalDensity x) x:=by
    convert (j1_der x).pow 2 using 1
    · rfl
    · simp [classicalDensity] <;>ring
  have C:HasDerivAt (fun u:ℝ=>hlThermal (u/g)-1) (hlJet (x/g)/g) x:=by
    have H:=((hl_deriv (x/g)).comp x ((hasDerivAt_id' x).div_const g)).sub_const 1
    convert H using 1 <;>simp only [Function.comp_apply,one_div,div_eq_mul_inv] <;>ring
  have H:=A.mul C
  convert H using 1
  · rfl
  · unfold hlDiffDensity hlSubDensity;ring

theorem hlBoundary_zero(g:ℝ):hlBoundary g 0=0:=by simp [hlBoundary,hl_zero]

theorem hlBoundary_inf {g:ℝ}(G:0< g):Tendsto (hlBoundary g) atTop (𝓝 0):=by
  have H:Tendsto j1Sq atTop (𝓝 0):=by
    unfold j1Sq
    have J:=j1_infinity.pow 2
    simpa only [Pi.pow_apply,zero_pow (by decide:2≠0)] using J
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  have P:0< x/g:=div_pos X G
  have K:=thermal_factor_bound P
  have Q:|hlThermal (x/g)-1|≤1:=by rw [hl_eq_bose P];exact abs_le.mpr ⟨by linarith [K.1],by linarith [K.2]⟩
  unfold hlBoundary
  rw [norm_mul,Real.norm_eq_abs (j1Sq x),abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Q (sq_nonneg _)).trans_eq (mul_one _)

theorem actual_subleading_identity {g:ℝ}(G:0< g):
    actualC23 g-g=∫x in Ioi (0:ℝ),hlSubDensity g x:=by
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun x _=>hlBoundary_der G x)
    (((hlDiff_L1 G).const_mul (-4)).add ((hlSub_L1 G).div_const g)) (hlBoundary_inf G)
  rw [hlBoundary_zero,sub_zero,integral_add ((hlDiff_L1 G).const_mul (-4)) ((hlSub_L1 G).div_const g),
    integral_const_mul,integral_div] at E
  have J:(∫x in Ioi (0:ℝ),hlDiffDensity g x)=
      (∫x in Ioi (0:ℝ),strongDensity g x)-1/4:=by
    have R:IntegrableOn (strongDensity g) (Ioi (0:ℝ)):=by
      apply classicalDensity_L1.norm.mono' (strongDensity_meas g).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
      have P:=thermal_factor_bound (div_pos X G)
      unfold strongDensity
      rw [norm_mul,Real.norm_eq_abs (boseMoment 1 _),abs_of_nonneg P.1]
      exact (mul_le_mul_of_nonneg_left P.2 (norm_nonneg _)).trans_eq (mul_one _)
    rw [←classical_period,←integral_sub R classicalDensity_L1]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x X
    unfold hlDiffDensity strongDensity
    rw [hl_eq_bose (div_pos X G)]
    ring
  rw [J] at E
  have C:actualC23 g=4*(∫x in Ioi (0:ℝ),strongDensity g x)*g:=
    (div_eq_iff G.ne').mp (actualC23_strong_change G)
  rw [C]
  field_simp [G.ne'] at E
  linarith

theorem subleading_integral_limit:
    Tendsto (fun g:ℝ=>∫x in Ioi (0:ℝ),hlSubDensity g x) atTop
      (𝓝 (-(1/2)*(∫x in Ioi (0:ℝ),j1Sq x))) :=by
  rw [←integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x=>‖j1Sq x‖)
    (Eventually.of_forall fun g=>(hlSub_cont g).aestronglyMeasurable) ?_ j1Sq_L1.norm.integrableOn ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    unfold hlSubDensity
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hl_jet_bound (div_nonneg X.le G.le)) (norm_nonneg _)).trans_eq (mul_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have A:Tendsto (fun g:ℝ=>x/g) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul x
    have B:=(hl_jet_cont.tendsto 0).comp A
    rw [hl_jet_zero] at B
    simpa [hlSubDensity,Function.comp_def,mul_comm] using B.const_mul (j1Sq x)

theorem actual_subleading_limit:
    Tendsto (fun g:ℝ=>actualC23 g-g) atTop (𝓝 (-(1/2)*(∫x in Ioi (0:ℝ),j1Sq x))):=by
  apply subleading_integral_limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  exact (actual_subleading_identity G).symm

#print axioms actual_subleading_identity
#print axioms actual_subleading_limit
end AdS5CFT4.Perturbative.BES
