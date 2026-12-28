import AdS5CFT4.SUSY.ExchangeLogSlope

/-! # The protected-subtracted exchange interval
An exponential approximation would not be uniform in the second Mellin
frequency. The Lipschitz bound gives a merely linear cost, integrable
against the real Gamma contour. On rescaling t=Rx the density tends
to (2−z) on (0,1) and to zero outside. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone

def price (z:ℂ):ℝ:=5+‖z‖
def avg (z:ℂ)(R:ℝ):=∫x,density z R (R*x)

theorem dcont (z:ℂ)(R:ℝ):Continuous (density z R):=by
  have h:Continuous (oneEnd z):=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sigmoid.log (fun x↦(sigmoid_pos x).ne'))).mul_const _)
  exact (remain_cont z).mul (h.comp (continuous_const.sub continuous_id))
theorem norm_addexp (t:ℝ):‖(2:ℂ)+(exp (-t):ℂ)‖=2+exp (-t):=by
  rw [show (2:ℂ)+(exp (-t):ℂ)=((2+exp (-t):ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
theorem remain_pos (z:ℂ)(d:2≤z.re){t:ℝ}(T:0≤t):‖remain z t‖≤price z:=by
  have D:0≤z.re:=by linarith
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_addexp]
  have X:exp (-t)≤1:=exp_le_one_iff.mpr (by linarith)
  have B: (2+exp (-t))*‖oneEnd z t‖≤(2+exp (-t)):=mul_le_of_le_one_right (by positivity) (one_le _ D _)
  unfold price;linarith only [slope_bound z D t,B,X]
theorem remain_left (z:ℂ)(d:2≤z.re){t:ℝ}(T:t≤0):‖remain z t‖≤5*exp t:=by
  have D:0≤z.re:=by linarith
  have A:‖slopeEnd z t‖≤2*exp t:=by
    unfold slopeEnd;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (norm_sub_le ..).trans (by rw [norm_one];linarith only [one_le z D t])
  have a:‖oneEnd z t‖≤exp t:= (one_exp z D t).trans (exp_le_exp.mpr (by nlinarith only [T,d,mul_nonpos_of_nonpos_of_nonneg T (show 0≤z.re-1 by linarith)]))
  have b:exp (-t)*‖oneEnd z t‖≤exp t:=by
    apply (mul_le_mul_of_nonneg_left (one_exp z D t) (exp_pos _).le).trans
    rw [←exp_add];apply exp_le_exp.mpr;nlinarith only [mul_nonpos_of_nonpos_of_nonneg T (sub_nonneg.mpr d)]
  apply (norm_add_le ..).trans;rw [norm_mul,norm_addexp,add_mul];linarith only [A,a,b]
theorem remain_all (z:ℂ)(d:2≤z.re)(t:ℝ):‖remain z t‖≤price z:=by
  rcases le_total 0 t with h|h
  · exact remain_pos z d h
  · apply (remain_left z d h).trans;have B:=exp_le_one_iff.mpr h;unfold price;linarith only [B,norm_nonneg z]
theorem left (z:ℂ)(d:2≤z.re){R t:ℝ}(t0:t≤0):‖density z R t‖≤price z*exp t:=by
  unfold density;rw [norm_mul];apply (mul_le_of_le_one_right (norm_nonneg _) (one_le _ (by linarith) _)).trans
  apply (remain_left z d t0).trans;apply mul_le_mul_of_nonneg_right _ (exp_pos _).le;unfold price;linarith only [norm_nonneg z]
theorem right (z:ℂ)(d:2≤z.re){R t:ℝ}(t0:R≤t):‖density z R t‖≤price z*exp (R-t):=by
  unfold density;rw [norm_mul];apply mul_le_mul (remain_all z d t) _ (norm_nonneg _) (by unfold price;positivity)
  apply (one_exp _ (by linarith) _).trans;apply exp_le_exp.mpr
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t0) (show 0≤z.re-1 by linarith)]
theorem middle (z:ℂ)(d:2≤z.re)(R t:ℝ):‖density z R t‖≤price z:=by
  unfold density;rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) (one_le _ (by linarith) _)).trans (remain_all z d t)

theorem major (z:ℂ)(d:2≤z.re){R:ℝ}(H:1≤R)(x:ℝ):‖density z R (R*x)‖≤price z*env 1 x:=by
  have rn:0≤R:=by linarith
  have pn:0≤price z:=by unfold price;positivity
  by_cases l:x≤0
  · have E:env 1 x=exp x:=by simp [env,Set.indicator_of_mem (show x∈Iic 0 from l),Set.indicator_of_notMem (show x∉Ioc 0 1 from fun q↦l.not_gt q.1),Set.indicator_of_notMem (show x∉Ioi (1:ℝ) by intro h;change 1<x at h;linarith)]
    rw [E];apply (left z d (mul_nonpos_of_nonneg_of_nonpos rn l)).trans;gcongr
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr H) l]
  · by_cases r:x≤1
    · have E:env 1 x=1:=by simp [env,Set.indicator_of_notMem (show x∉Iic 0 from l),Set.indicator_of_mem (show x∈Ioc 0 1 from ⟨lt_of_not_ge l,r⟩),Set.indicator_of_notMem (show x∉Ioi 1 from r.not_gt)]
      rw [E,mul_one];exact middle z d R (R*x) 
    · have E:env 1 x=exp (1-x):=by simp [env,Set.indicator_of_notMem (show x∉Iic 0 from l),Set.indicator_of_notMem (show x∉Ioc 0 1 from fun q↦r q.2),Set.indicator_of_mem (show x∈Ioi 1 from lt_of_not_ge r)]
      have t:R≤R*x:=by nlinarith only [mul_nonneg rn (sub_nonneg.mpr (le_of_not_ge r))]
      rw [E];apply (right z d t).trans;apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) pn
      nlinarith only [mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr (le_of_not_ge r))]

theorem point (z:ℂ)(d:2≤z.re){x:ℝ}(l:x≠0)(r:x≠1):
   Tendsto (fun R↦density z R (R*x)) atTop (𝓝 ((Ioo (0:ℝ) 1).indicator (fun _↦2-z) x)):=by
  by_cases a:x<0
  · rw [Set.indicator_of_notMem (show x∉Ioo 0 1 from fun q↦a.asymm q.1)]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _↦norm_nonneg _))
      ((eventually_ge_atTop (0:ℝ)).mono (fun R h↦left z d (mul_nonpos_of_nonneg_of_nonpos h a.le)))
    simpa [Function.comp_def] using (tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg a).mpr tendsto_id)).const_mul (price z)
  · by_cases b:1<x
    · rw [Set.indicator_of_notMem (show x∉Ioo 0 1 from fun q↦b.asymm q.2)]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _↦norm_nonneg _))
        ((eventually_ge_atTop (0:ℝ)).mono (fun R h↦right z d (show R≤R*x by nlinarith only [mul_nonneg h (sub_nonneg.mpr b.le)])))
      simpa [Function.comp_def,mul_sub] using (tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg (show 1-x<0 by linarith)).mpr tendsto_id)).const_mul (price z)
    · have X:0<x:=lt_of_le_of_ne (le_of_not_gt a) l.symm
      have Y:x<1:=lt_of_le_of_ne (le_of_not_gt b) r
      rw [Set.indicator_of_mem (show x∈Ioo 0 1 from ⟨X,Y⟩)]
      simpa [density,Function.comp_def,mul_sub] using
        ((remain_lim z).comp ((tendsto_mul_const_atTop_of_pos X).mpr tendsto_id)).mul
          ((one_lim z).comp ((tendsto_mul_const_atTop_of_pos (show 0<1-x by linarith)).mpr tendsto_id))

theorem limit (z:ℂ)(d:2≤z.re):Tendsto (avg z) atTop (𝓝 (2-z)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (F:=fun R x↦density z R (R*x)) (μ:=(volume:Measure ℝ))
    (f:=(Ioo (0:ℝ) 1).indicator (fun _↦2-z)) (fun x↦price z*env 1 x)
    (Eventually.of_forall (fun R↦((dcont z R).comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
    ((eventually_ge_atTop (1:ℝ)).mono (fun R h↦ae_of_all _ (major z d h))) ((env_int zero_lt_one).const_mul (price z))
    (by filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ)] with x l r;exact point z d l r)
  unfold avg;simpa [integral_indicator measurableSet_Ioo,integral_const] using H

theorem bound (z:ℂ)(d:2≤z.re){R:ℝ}(r:1≤R):‖avg z R‖≤ price z*(∫x,env 1 x):=by
  rw [←integral_const_mul];exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ (fun _↦norm_nonneg _)) ((env_int zero_lt_one).const_mul (price z)) (ae_of_all _ (major z d r)))

#print axioms limit
end AdS5CFT4.SUSY.ExchangeLC
