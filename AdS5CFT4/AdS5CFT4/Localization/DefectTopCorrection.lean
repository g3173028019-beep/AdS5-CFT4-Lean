import AdS5CFT4.Localization.DefectTopOPE
/-! # First controlled non-Gaussian correction to the planar defect saddle
All quantities are from the same original compact sinh measure as
DefectTopSaddle. The rationalized exponent difference and uniform
polynomial times Gaussian envelope justify the first correction to
every fixed moment; an unbounded formal Taylor expansion is not used.
-/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopCorrection
open DefectTopSaddle DefectTopMoment DefectTopOPE
def gauss(x:ℝ):ℝ:=exp (-x^2/2)
def small (L x:ℝ):ℝ:=x^4/(2*L*(1+rad L x)^2)
def corr(L x:ℝ):ℝ:=L*(K L x-gauss x/2)
theorem small_pos {L:ℝ}(H:0< L)(x:ℝ):0≤ small L x:=by unfold small;positivity
theorem rad_unit {L:ℝ}(H:0< L)(x:ℝ):0≤rad L x ∧ rad L x≤1:=by
  constructor
  · exact sqrt_nonneg _
  · unfold rad;apply sqrt_le_iff.mpr;constructor
    · norm_num
    · nlinarith only [div_nonneg (sq_nonneg x) H.le]
theorem small_identity {L x:ℝ}(H:0< L)(P:x^2≤L):
    L*rad L x-L= -x^2/2-small L x:=by
  have R:0≤1-x^2/L:=by have Q:x^2/L≤1:=(div_le_iff₀ H).mpr (by linarith);linarith
  have S:(rad L x)^2=1-x^2/L:=sq_sqrt R
  have F:0<1+rad L x:=by unfold rad;positivity
  rw [exponent H P];unfold small
  have V:L*(rad L x)^2=L-x^2:=by rw [S];field_simp [H.ne'] <;> ring
  field_simp [H.ne',F.ne']
  nlinarith only [congrArg (fun z:ℝ ↦x^2*z) V]
theorem corr_form {L x:ℝ}(H:0< L)(P:x^2≤L):
    corr L x=gauss x/2*(L*(exp (-small L x)-1))-L*exp (-L*rad L x-L)/2:=by
  unfold corr gauss
  rw [K_split,small_identity H P,sub_eq_add_neg (-x^2/2) (small L x),exp_add];ring
theorem small_mass_bound {L:ℝ}(H:0< L)(x:ℝ):L*small L x≤x^4/2:=by
  have M:1≤1+rad L x:=by linarith [(rad_unit H x).1]
  have P:0<1+rad L x:=by linarith
  have N:(1+rad L x)^2≥1:=by nlinarith [sq_nonneg (rad L x),(rad_unit H x).1]
  calc L*small L x=(x^4/2)/(1+rad L x)^2:=by unfold small;field_simp [H.ne',P.ne'] <;> ring
       _≤x^4/2:=(div_le_iff₀ (sq_pos_of_pos P)).mpr (by nlinarith only [mul_nonneg (show 0≤x^4/2 by positivity) (sub_nonneg.mpr N)])
theorem back_bound {L x:ℝ}(H:0< L)(P:x^2≤L):
    L*exp (-L*rad L x-L)≤2*gauss x:=by
  have A:exp (-L*rad L x-L)≤exp (-L):=exp_le_exp.mpr (by nlinarith only [mul_nonneg H.le (rad_unit H x).1])
  have B:L≤2*exp (L/2):=by linarith [add_one_le_exp (L/2)]
  calc L*exp (-L*rad L x-L)≤L*exp (-L):=mul_le_mul_of_nonneg_left A H.le
       _≤2*exp (L/2)*exp (-L):=mul_le_mul_of_nonneg_right B (exp_pos _).le
       _=2*exp (-L/2):=by rw [mul_assoc,←exp_add];congr 2;ring
       _≤2*gauss x:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
theorem corr_bound {L:ℝ}(H:0< L)(x:ℝ):|corr L x|≤(x^4/4+x^2/2+1)*gauss x:=by
  have Z:corr L x≤0:=mul_nonpos_of_nonneg_of_nonpos H.le (sub_nonpos.mpr (K_bound H x))
  rw [abs_of_nonpos Z]
  by_cases P:x^2≤L
  · rw [corr_form H P]
    have N:L*(1-exp (-small L x))≤L*small L x:=by
      apply mul_le_mul_of_nonneg_left _ H.le
      linarith [add_one_le_exp (-small L x)]
    have A:=N.trans (small_mass_bound H x)
    have X:=mul_le_mul_of_nonneg_left A (show 0≤gauss x/2 by unfold gauss;positivity)
    have Y:=back_bound H P
    nlinarith only [X,Y,mul_nonneg (show 0≤x^2/2 by positivity) (show 0≤gauss x by unfold gauss;positivity)]
  · unfold corr;rw [zero_of_outside H (lt_of_not_ge P)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge P))) (show 0≤gauss x/2 by unfold gauss;positivity),
      mul_nonneg (show 0≤x^4/4+1 by positivity) (show 0≤gauss x by unfold gauss;positivity)]
theorem small_zero (x:ℝ):Tendsto (fun L:ℝ ↦small L x) atTop (𝓝 0):=by
  have A:Tendsto (fun L:ℝ ↦x^4/(2*L)) atTop (𝓝 0):=by
    convert (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (x^4/2) using 1
    · funext L;ring
    · simp
  have B:Tendsto (fun L:ℝ ↦(1+rad L x)^2) atTop (𝓝 4):=by
    convert ((rad_limit x).const_add 1).pow 2 using 1 <;> norm_num
  convert A.div B (by norm_num) using 1
  · funext L;change x^4/(2*L*(1+rad L x)^2)=(x^4/(2*L))/(1+rad L x)^2;rw [div_div]
  · norm_num
theorem small_mass_limit (x:ℝ):Tendsto (fun L:ℝ ↦L*small L x) atTop (𝓝 (x^4/8)):=by
  have B:Tendsto (fun L:ℝ ↦2*(1+rad L x)^2) atTop (𝓝 8):=by
    convert (((rad_limit x).const_add 1).pow 2).const_mul 2 using 1 <;> norm_num
  have A:Tendsto (fun L:ℝ ↦x^4/(2*(1+rad L x)^2)) atTop (𝓝 (x^4/8)):=
    tendsto_const_nhds.div B (by norm_num)
  apply A.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  unfold small
  have Q:1+rad L x≠0:=by unfold rad;positivity
  field_simp [H.ne',Q] <;> ring
def expslope(x:ℝ):ℝ:=dslope (fun v:ℝ ↦exp (-v)) 0 x
theorem slope_value:expslope 0= -1:=by
  unfold expslope;rw [dslope_same]
  simpa using (((hasDerivAt_id (0:ℝ)).neg).exp).deriv
theorem slope_cont:ContinuousAt expslope 0:=by
  unfold expslope;apply continuousAt_dslope_same.mpr;fun_prop
theorem slope_exact (x:ℝ):exp (-x)-1=x*expslope x:=by
  simpa [expslope,smul_eq_mul] using (sub_smul_dslope (fun v:ℝ ↦exp (-v)) 0 x).symm
theorem forward_limit(x:ℝ):
    Tendsto (fun L:ℝ ↦L*(exp (-small L x)-1)) atTop (𝓝 (-x^4/8)):=by
  have P:Tendsto (fun L:ℝ ↦expslope (small L x)) atTop (𝓝 (-1)):=by
    rw [←slope_value];exact slope_cont.tendsto.comp (small_zero x)
  convert (small_mass_limit x).mul P using 1
  · funext L;rw [slope_exact];ring
  · ring
theorem back_limit(x:ℝ):Tendsto (fun L:ℝ ↦L*exp (-L*rad L x-L)) atTop (𝓝 0):=by
  have R:Tendsto (fun L:ℝ ↦L*exp (-L)) atTop (𝓝 0):=by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds R
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L H;positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_nonneg H.le (rad_unit H x).1])) H.le
theorem corr_limit(x:ℝ):Tendsto (fun L:ℝ ↦corr L x) atTop (𝓝 (-x^4*gauss x/16)):=by
  have A:Tendsto (fun L:ℝ ↦gauss x/2*(L*(exp (-small L x)-1))-L*exp (-L*rad L x-L)/2)
      atTop (𝓝 (-x^4*gauss x/16)):=by
    convert ((forward_limit x).const_mul (gauss x/2)).sub ((back_limit x).div_const 2) using 1
    ring
  apply A.congr';filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (x^2)] with L H P
  exact (corr_form H P).symm
#print axioms corr_bound
#print axioms corr_limit
end AdS5CFT4.Localization.DefectTopCorrection
