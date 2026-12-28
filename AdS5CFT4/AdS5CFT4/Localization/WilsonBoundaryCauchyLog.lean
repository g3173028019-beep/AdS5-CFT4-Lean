import AdS5CFT4.Localization.WilsonBoundaryCauchyRow
/-! A true positive Fubini proof of
∫_{q>0} (2a/π)/(q²+a²) log(1+q²/x²) dq=2log(1+a/x).
This elementary identity replaces the more demanding Binet
Gamma integral and will be applied at every Euler-product cell. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def rowPrim(a t:ℝ):ℝ:= -2*Real.log (1+a/t)
lemma rowPrim_D{a t:ℝ}(A:0<a)(T:0<t):HasDerivAt (rowPrim a) (rowMarg a t) t:=by
  have U:HasDerivAt (fun s:ℝ=>1+a/s) (-(a/t^2)) t:=by
    convert ((hasDerivAt_const t a).div (hasDerivAt_id t) T.ne').const_add 1 using 1
    · rfl
    · simp only [id_eq,zero_mul,mul_one,zero_sub,neg_div]
  unfold rowPrim rowMarg
  convert (U.log (by positivity)).const_mul (-2) using 1
  have N:a+t≠0:=by positivity
  field_simp [T.ne',N]
  <;> ring
lemma rowPrim_top(a:ℝ):Tendsto (rowPrim a) atTop (𝓝 0):=by
  have T:Tendsto (fun x:ℝ=>1+a/x) atTop (𝓝 1):=by simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.const_mul a).const_add 1)
  have H:=(Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp T
  change Tendsto (fun x:ℝ=> -2*Real.log (1+a/x)) atTop (𝓝 0)
  simpa [Function.comp_def] using H.const_mul (-2)
lemma rowMarg_nonneg{a t:ℝ}(A:0<a)(T:0<t):0≤rowMarg a t:=by unfold rowMarg;positivity
lemma rowMarg_int{a x:ℝ}(A:0<a)(X:0<x):IntegrableOn (rowMarg a) (Ioi x):=
  integrableOn_Ioi_deriv_of_nonneg' (fun t T=>rowPrim_D A (X.trans_le T))
    (fun t T=>rowMarg_nonneg A (X.trans T)) (rowPrim_top a)
lemma rowMarg_val{a x:ℝ}(A:0<a)(X:0<x):
    (∫t in Ioi x,rowMarg a t)=2*Real.log (1+a/x):=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t T=>rowPrim_D A (X.trans_le T)) (rowMarg_int A X) (rowPrim_top a)]
  unfold rowPrim
  ring

def rowJoint(a:ℝ)(p:ℝ×ℝ):ℝ:=row p.2 p.1*cauchyWeight a p.2
lemma rowJoint_meas(a:ℝ):Measurable (rowJoint a):=by unfold rowJoint row cauchyWeight;fun_prop

lemma rowJoint_int{a x:ℝ}(A:0<a)(X:0<x):
    Integrable (rowJoint a) ((volume.restrict (Ioi x)).prod (volume.restrict (Ioi 0))):=by
  apply (integrable_prod_iff (rowJoint_meas a).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact row_q_int A (X.trans (show x<t from T))
  · apply (rowMarg_int A X).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi,(volume.restrict (Ioi x)).ae_ne a] with t T N
    have P:0<t:=X.trans (show x<t from T)
    rw [←row_q_marg A P N]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by unfold rowJoint;dsimp only;rw [Real.norm_of_nonneg (mul_nonneg (row_nonneg q P) (cauchyWeight_nonneg A q))])

lemma cauchyLog_integrable{a x:ℝ}(A:0<a)(X:0<x):
    IntegrableOn (fun q=>poleLog q x*cauchyWeight a q) (Ioi 0):=by
  apply (rowJoint_int A X).integral_prod_right.congr
  exact ae_of_all _ (fun q=>by unfold rowJoint;dsimp only;rw [integral_mul_const,row_t_marg q X])

theorem cauchyLog{a x:ℝ}(A:0<a)(X:0<x):
    (∫q in Ioi (0:ℝ),poleLog q x*cauchyWeight a q)=2*Real.log (1+a/x):=by
  have J:=rowJoint_int A X
  have E:(∫q in Ioi (0:ℝ),poleLog q x*cauchyWeight a q)=∫p,rowJoint a p ∂((volume.restrict (Ioi x)).prod (volume.restrict (Ioi (0:ℝ)))):=by
    rw [integral_prod_symm _ J]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by unfold rowJoint;dsimp only;rw [integral_mul_const,row_t_marg q X])
  rw [E,integral_prod _ J,←rowMarg_val A X]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,(volume.restrict (Ioi x)).ae_ne a] with t T N
  exact row_q_marg A (X.trans (show x<t from T)) N

#print axioms cauchyLog_integrable
#print axioms cauchyLog
end AdS5CFT4.Localization.BoundaryDressing
