import AdS5CFT4.Perturbative.OctagonPhysicalMassLimit
/-! First-loop symmetric massless scalar triangle on the positive
projective Feynman parameter chart. The actual x ray is evaluated
before comparing its remaining y integral to the UD representation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open scoped Topology Interval

def rayKernel(A B D x:ℝ):ℝ:=1/((x+A)*(D*x+B))
def rayPrim(A B D x:ℝ):ℝ:= -log ((x+A)/(D*x+B))/(A*D-B)

theorem ray_local(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(r:ℝ):
    IntegrableOn (rayKernel A B D) (Ioc 0 r):=by
  by_cases R:0≤r
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le R).mp
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le R]
    unfold rayKernel
    have C:Continuous (fun x:ℝ=>(x+A)*(D*x+B)):=
      (continuous_id.add continuous_const).mul ((continuous_const.mul continuous_id).add continuous_const)
    exact continuousOn_const.div C.continuousOn (fun x X=>by
      have P:0≤x:=X.1
      exact (mul_pos (add_pos_of_nonneg_of_pos P a) (add_pos_of_nonneg_of_pos (mul_nonneg d.le P) b)).ne')
  · rw [Ioc_eq_empty (by linarith)];exact integrableOn_empty

theorem rayPrim_cont(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B)(r:ℝ)(R:0≤r):
    ContinuousOn (rayPrim A B D) (Icc 0 r):=by
  have C:ContinuousOn (fun x:ℝ=>(x+A)/(D*x+B)) (Icc 0 r):=by
    apply (continuous_id.add continuous_const).continuousOn.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    intro x X
    have P:0≤x:=X.1
    exact (add_pos_of_nonneg_of_pos (mul_nonneg d.le P) b).ne'
  unfold rayPrim
  exact (C.log (fun x X=>by
    have P:0≤x:=X.1
    exact (div_pos (add_pos_of_nonneg_of_pos P a) (add_pos_of_nonneg_of_pos (mul_nonneg d.le P) b)).ne')).neg.div_const _

theorem rayPrim_jet(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B)(x:ℝ)(X:0<x):
    HasDerivAt (rayPrim A B D) (rayKernel A B D x) x:=by
  have P:0<D*x+B:=by positivity
  have U:0<x+A:=by positivity
  have E:=(((hasDerivAt_id x).add_const A).div
    (((hasDerivAt_id x).const_mul D).add_const B) P.ne').log (div_pos U P).ne'
  have F:=E.neg.div_const (A*D-B)
  convert F using 1
  · rfl
  · unfold rayKernel
    simp only [Pi.div_apply,id_eq]
    field_simp [P.ne',U.ne',Q.ne']
    ring

theorem rayPrim_limit(A B D:ℝ)(d:0<D):
    Tendsto (rayPrim A B D) atTop (𝓝 (log D/(A*D-B))):=by
  have aLim:Tendsto (fun x:ℝ=>1+A/x) atTop (𝓝 1):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul A).const_add 1
  have bLim:Tendsto (fun x:ℝ=>D+B/x) atTop (𝓝 D):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul B).const_add D
  have L:Tendsto (fun x:ℝ=>(x+A)/(D*x+B)) atTop (𝓝 (1/D)):=by
    apply (aLim.div bLim d.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    change (1+A/x)/(D+B/x)=(x+A)/(D*x+B)
    rw [show 1+A/x=(x+A)/x by field_simp,show D+B/x=(D*x+B)/x by field_simp]
    exact div_div_div_cancel_right₀ X.ne' _ _
  unfold rayPrim
  have H:=((continuousAt_log (div_pos one_pos d).ne').tendsto.comp L).neg.div_const (A*D-B)
  simpa only [Function.comp_def,log_div one_ne_zero d.ne',log_one,zero_sub,neg_neg] using H

theorem rayCut(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B)(r:ℝ)(R:0≤r):
    (∫x in 0..r,rayKernel A B D x)=rayPrim A B D r-rayPrim A B D 0:=by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le R
    (rayPrim_cont A B D a b d Q r R)
    (fun x X=>rayPrim_jet A B D a b d Q x X.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le R).mpr (ray_local A B D a b d r))

theorem rayCut_limit(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B):
    Tendsto (fun r:ℝ=>∫x in 0..r,rayKernel A B D x) atTop (𝓝 (log (A*D/B)/(A*D-B))):=by
  have H: Tendsto (fun r:ℝ=>rayPrim A B D r-rayPrim A B D 0) atTop
      (𝓝 (log (A*D/B)/(A*D-B))):=by
    have F:log D/(A*D-B)-rayPrim A B D 0=log (A*D/B)/(A*D-B):=by
      unfold rayPrim
      rw [mul_zero,zero_add,zero_add,log_div a.ne' b.ne',log_div (mul_pos a d).ne' b.ne',
        log_mul a.ne' d.ne']
      ring
    rw [←F]
    exact (rayPrim_limit A B D d).sub_const _
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r R
  exact (rayCut A B D a b d Q r R).symm

theorem ray_L1(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B):
    IntegrableOn (rayKernel A B D) (Ioi 0):=by
  apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto (log (A*D/B)/(A*D-B)) 0
    (ray_local A B D a b d) tendsto_id
  apply (rayCut_limit A B D a b d Q).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r R
  apply intervalIntegral.integral_congr_Ioo_of_le R
  intro x X
  change rayKernel A B D x=‖rayKernel A B D x‖
  rw [Real.norm_of_nonneg]
  unfold rayKernel
  have P:0<x:=X.1
  positivity

theorem ray_integral(A B D:ℝ)(a:0<A)(b:0<B)(d:0<D)(Q:0<A*D-B):
    (∫x in Ioi 0,rayKernel A B D x)=log (A*D/B)/(A*D-B):=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (ray_L1 A B D a b d Q) tendsto_id)
    (rayCut_limit A B D a b d Q)

#print axioms ray_integral
end AdS5CFT4.Perturbative.Octagon
