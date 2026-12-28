import AdS5CFT4.Perturbative.StrongOctagonMomentum
/-! True limiting regular and collinear remainders by dominated
convergence in the measured momentum, including the distinct
l→0 and l→∞ physical limits on the selected symmetric ray. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StrongOctagon
open Real Set Filter MeasureTheory
open scoped Topology

theorem E_ge_mass(l p:ℝ)(L:0≤l):l≤E l p:=by
  unfold E
  have H:=sq_sqrt (by positivity:0≤p^2+l^2)
  nlinarith [sqrt_nonneg (p^2+l^2),sq_nonneg p]

theorem momKernel_zero_point(p:ℝ)(P:0<p):
    Tendsto (fun l:ℝ=>momKernel l p) (𝓝[>] 0) (𝓝 (F p)):=by
  have C:ContinuousAt (fun l:ℝ=>momKernel l p) 0:=by
    unfold momKernel E
    have A:Continuous (fun l:ℝ=>sqrt (p^2+l^2)):=
      continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    have D:Continuous (fun l:ℝ=>l^2+2*p^2):=(continuous_id.pow 2).add continuous_const
    exact ((continuous_const.div D (fun l=>by
      change l^2+2*p^2≠0
      positivity)).mul (F_cont.comp A)).continuousAt
  have A:Tendsto (fun l:ℝ=>momKernel l p) (𝓝[>] (0:ℝ)) (𝓝 (momKernel 0 p)):=
    C.tendsto.mono_left nhdsWithin_le_nhds
  have D:momKernel 0 p=F p:=by
    unfold momKernel E
    rw [zero_pow (by decide:2≠0),zero_add,add_zero,sqrt_sq P.le,div_self (by positivity),one_mul]
  simpa only [D] using A

theorem momKernel_infty_point(p:ℝ)(P:0<p):
    Tendsto (fun l:ℝ=>momKernel l p) atTop (𝓝 0):=by
  have T:Tendsto (fun l:ℝ=>exp (-l)) atTop (𝓝 0):=by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  apply squeeze_zero' (Eventually.of_forall (fun l=>(momKernel_bound l p P).1)) _ T
  filter_upwards [eventually_ge_atTop (0:ℝ)] with l L
  have A:0<l^2+2*p^2:=by positivity
  have B:2*p^2/(l^2+2*p^2)≤1:=(div_le_one A).mpr (by nlinarith [sq_nonneg l])
  unfold momKernel
  calc
    _≤1*F (E l p):=mul_le_mul_of_nonneg_right B (F_bound _).1
    _≤exp (-(E l p)):=by rw [one_mul];exact (F_bound _).2
    _≤exp (-l):=exp_le_exp.mpr (neg_le_neg (E_ge_mass l p L))

theorem freeArea_zero:Tendsto freeArea (𝓝[>] 0) (𝓝 (π/12)):=by
  have A:Tendsto (fun l:ℝ=>∫p in Ioi 0,momKernel l p) (𝓝[>] 0) (𝓝 (∫p in Ioi 0,F p)):=by
    refine tendsto_integral_filter_of_dominated_convergence F
      (Eventually.of_forall fun l=>(momKernel_meas l).aestronglyMeasurable)
      ?_ F_L1 ?_
    · exact Eventually.of_forall fun l=>by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
        rw [Real.norm_of_nonneg (momKernel_bound l p P).1]
        exact (momKernel_bound l p P).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
      exact momKernel_zero_point p P
  rw [F_mass] at A
  have B:(1/π)*(π^2/12)=π/12:=by field_simp [pi_ne_zero] <;> ring
  unfold freeArea
  simpa only [B] using A.const_mul (1/π)

theorem freeArea_infty:Tendsto freeArea atTop (𝓝 0):=by
  have A:Tendsto (fun l:ℝ=>∫p in Ioi 0,momKernel l p) atTop (𝓝 (∫p in Ioi (0:ℝ),(0:ℝ))) :=by
    refine tendsto_integral_filter_of_dominated_convergence F
      (Eventually.of_forall fun l=>(momKernel_meas l).aestronglyMeasurable)
      ?_ F_L1 ?_
    · exact Eventually.of_forall fun l=>by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
        rw [Real.norm_of_nonneg (momKernel_bound l p P).1]
        exact (momKernel_bound l p P).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
      exact momKernel_infty_point p P
  unfold freeArea
  simpa using A.const_mul (1/π)

theorem F_infty:Tendsto F atTop (𝓝 0):=by
  have A:Tendsto (fun x:ℝ=>exp (-x)) atTop (𝓝 0):=by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  exact squeeze_zero' (Eventually.of_forall fun x=>(F_bound x).1)
    (Eventually.of_forall fun x=>(F_bound x).2) A

theorem remainder_regular:
    Tendsto remainder (𝓝[>] 0) (𝓝 (5*π/4-(log 2)^2/2)):=by
  have A:Tendsto (fun l:ℝ=>F (l/sqrt 2)) (𝓝[>] 0) (𝓝 (log 2)):=by
    have E:Tendsto (fun l:ℝ=>l/sqrt 2) (𝓝[>] 0) (𝓝 0):=by
      have A:ContinuousAt (fun l:ℝ=>l/sqrt 2) 0:=(continuous_id.div_const _).continuousAt
      simpa only [zero_div] using A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [F_zero,Function.comp_def] using F_cont.continuousAt.tendsto.comp E
  have B:=((freeArea_zero.const_add (7*π/6)).sub ((A.pow 2).div_const 2))
  unfold remainder
  convert B using 1
  ring

theorem remainder_collinear:Tendsto remainder atTop (𝓝 (7*π/6)):=by
  have A:Tendsto (fun l:ℝ=>l/sqrt 2) atTop atTop:=
    tendsto_id.atTop_div_const (by positivity)
  have B:=F_infty.comp A
  unfold remainder
  simpa only [Function.comp_def,add_zero,zero_pow (by decide:2≠0),zero_div,sub_zero] using
    (freeArea_infty.const_add (7*π/6)).sub ((B.pow 2).div_const 2)

#print axioms remainder_regular
#print axioms remainder_collinear
end AdS5CFT4.Perturbative.StrongOctagon
