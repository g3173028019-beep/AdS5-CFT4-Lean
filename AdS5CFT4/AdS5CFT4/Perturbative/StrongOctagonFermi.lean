import AdS5CFT4.Perturbative.OctagonSudakovCoefficients
/-! Real Fermi log in the selected AdS3 eight-cusp remainder.
Its independent actual integral and derivative bounds are used
in the regular-mass expansion; no assumed TBA high-T series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StrongOctagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.Octagon (logistic logistic_pos logistic_cont logistic_bound
  expDecay expMoment_L1 fermiMom fermiMom_L1 oneMoment zeta2val)
open scoped Topology Interval

def F(x:ℝ):ℝ:=log (1+exp (-x))

theorem F_jet(x:ℝ):HasDerivAt F (-logistic x) x:=by
  have H:=(((hasDerivAt_id x).neg.exp).const_add 1).log (by positivity:1+exp (-x)≠0)
  convert H using 1
  · rfl
  · unfold logistic
    simp only [mul_neg,mul_one,neg_div,Pi.neg_apply,id_eq]
    rw [exp_neg]
    field_simp [show exp x≠0 from (exp_pos _).ne']
    ring

theorem F_cont:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(F_jet x).continuousAt)

theorem F_bound(x:ℝ):0≤F x ∧ F x≤exp (-x):=by
  unfold F
  constructor
  · exact log_nonneg (by linarith [exp_pos (-x)])
  · linarith [log_le_sub_one_of_pos (by positivity:0<1+exp (-x))]

theorem F_zero:F 0=log 2:=by norm_num [F]

theorem F_L1:IntegrableOn F (Ioi 0):=by
  have H:IntegrableOn (fun x:ℝ=>exp (-x)) (Ioi 0):=by simpa using expMoment_L1 0
  apply H.mono' F_cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (F_bound x).1]
  exact (F_bound x).2

theorem F_mass:(∫x in Ioi 0,F x)=π^2/12:=by
  have J(x:ℝ):HasDerivAt (fun y:ℝ=>y*F y) (F x-fermiMom 1 x) x:=by
    convert (hasDerivAt_id' x).mul (F_jet x) using 1
    unfold fermiMom;ring
  have T:Tendsto (fun x:ℝ=>x*F x) atTop (𝓝 0):=by
    have A:Tendsto (fun x:ℝ=>x*exp (-x)) atTop (𝓝 0):=by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    apply squeeze_zero' _ _ A
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
      exact mul_nonneg X (F_bound x).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
      exact mul_le_mul_of_nonneg_left (F_bound x).2 X
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=0)
    ((continuous_id.mul F_cont).continuousAt.continuousWithinAt)
    (fun x X=>J x) (F_L1.sub (fermiMom_L1 1)) T
  rw [integral_sub F_L1 (fermiMom_L1 1),oneMoment,zeta2val] at H
  simp only [Pi.mul_apply,id_eq,zero_mul,sub_self] at H
  linarith

theorem F_anti:Antitone F:=by
  apply antitone_of_deriv_nonpos
  · intro x;exact (F_jet x).differentiableAt
  · intro x
    rw [(F_jet x).deriv]
    exact neg_nonpos.mpr (logistic_pos x).le

theorem logistic_jet(x:ℝ):HasDerivAt logistic (-exp x/(1+exp x)^2) x:=by
  unfold logistic
  convert ((hasDerivAt_exp x).const_add 1).inv (by positivity:1+exp x≠0) using 1

theorem logistic_der_bound(x:ℝ):‖-exp x/(1+exp x)^2‖≤1/4:=by
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (exp_pos _),abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (exp x-1)]

theorem logistic_lip(x y:ℝ):|logistic x-logistic y|≤(1/4)*|x-y|:=by
  have H:∀v∈(univ:Set ℝ),DifferentiableAt ℝ logistic v:=fun v _=>(logistic_jet v).differentiableAt
  have B:∀v∈(univ:Set ℝ),‖deriv logistic v‖≤1/4:=fun v _=>by
    rw [(logistic_jet v).deriv]
    exact logistic_der_bound v
  simpa only [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le H B (mem_univ y) (mem_univ x))

def G(x:ℝ):ℝ:=F x-log 2+x/2

theorem G_jet(x:ℝ):HasDerivAt G (1/2-logistic x) x:=by
  have H:=((F_jet x).sub_const (log 2)).add ((hasDerivAt_id x).div_const 2)
  convert H using 1
  · rfl
  · ring

theorem G_zero:G 0=0:=by simp [G,F_zero]

theorem G_der_bound(x:ℝ)(X:0≤x):0≤1/2-logistic x ∧ 1/2-logistic x≤x/4:=by
  have P:1≤exp x:=one_le_exp_iff.mpr X
  have A:logistic x≤1/2:=by
    unfold logistic
    rw [one_div]
    exact inv_anti₀ (by norm_num :0<(2:ℝ)) (by linarith)
  have B:=logistic_lip 0 x
  have E:logistic 0=1/2:=by norm_num [logistic]
  rw [E,zero_sub,abs_neg,abs_of_nonneg X,abs_of_nonneg (sub_nonneg.mpr A)] at B
  exact ⟨sub_nonneg.mpr A, by linarith⟩

#print axioms F_mass
#print axioms G_der_bound
end AdS5CFT4.Perturbative.StrongOctagon
