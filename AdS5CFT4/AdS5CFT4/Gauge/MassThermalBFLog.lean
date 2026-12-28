import AdS5CFT4.Gauge.MassThermalBFKernel
import AdS5CFT4.Gauge.MassThermalRegular
/-! Exact BF source logarithm of the actual thermal scalar solution.
The integral of the endpoint model is obtained by a literal FTC,
and the earlier uniform pointwise difference gives an O(1) remainder.
This does not postulate the hypergeometric zero-balanced continuation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology

def primitive(x u:ℝ):ℝ:= -2*log (sqrt (1-u)+sqrt (1-u+x))
theorem primitive_jet {x u:ℝ}(hx:0<x)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (primitive x) (refLayer x u) u:=by
  have hp:0<1-u:=sub_pos.mpr hu.2
  have hq:0<1-u+x:=add_pos hp hx
  have p:=sqrt_pos.2 hp
  have q:=sqrt_pos.2 hq
  have a:=((hasDerivAt_id' u).const_sub 1).sqrt hp.ne'
  have b:=(((hasDerivAt_id' u).const_sub 1).add_const x).sqrt hq.ne'
  have d:=((a.add b).log (by dsimp;positivity)).const_mul (-2)
  unfold primitive refLayer
  apply d.congr_deriv
  simp only [Pi.add_apply]
  field_simp [p.ne',q.ne',(add_pos p q).ne']
  ring
theorem primitive_cont {x:ℝ}(hx:0<x):
    ContinuousOn (primitive x) (Icc (0:ℝ) 1):=by
  intro u hu
  unfold primitive
  have P:ContinuousAt (fun t:ℝ=>sqrt (1-t)) u:=(continuousAt_const.sub continuousAt_id).sqrt
  have Q:ContinuousAt (fun t:ℝ=>sqrt (1-t+x)) u:=((continuousAt_const.sub continuousAt_id).add continuousAt_const).sqrt
  have h:0<sqrt (1-u+x):=sqrt_pos.2 (by linarith [hu.2])
  exact (((P.add Q).log (add_pos_of_nonneg_of_pos (sqrt_nonneg _) h).ne').const_mul _).continuousWithinAt

theorem exact_refIntegral {x:ℝ}(hx:0<x):
    (∫u,refLayer x u ∂mu)= -log x+2*log (1+sqrt (1+x)):=by
  have I:IntervalIntegrable (refLayer x) volume 0 1:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact refLayer_integrable hx
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (primitive_cont hx) (fun u hu=>primitive_jet hx hu) I
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  change (∫u,refLayer x u ∂mu)=_ at E
  rw [E];unfold primitive
  simp only [sub_self,zero_add,sqrt_zero,sub_zero,sqrt_one,log_sqrt hx.le]
  ring
lemma powerHalf_integrable:Integrable (fun u:ℝ=>u^(-1/2:ℝ)) mu:=by
  have e:(fun u:ℝ=>u^(-1/2:ℝ))=betaWeight (1/2) 1:=by
    funext u;unfold betaWeight;norm_num
  rw [e];exact betaWeight_integrable (by norm_num) (by norm_num)
theorem errorBound_integrable:Integrable errorBound mu:=
  (integrable_const (2:ℝ)).add (powerHalf_integrable.const_mul 2)
theorem exact_errorBound_integral:(∫u,errorBound u ∂mu)=6:=by
  unfold errorBound
  rw [integral_add (integrable_const _) (powerHalf_integrable.const_mul _),integral_const,integral_const_mul]
  have E:(∫u:ℝ,u^(-1/2:ℝ) ∂mu)=2:=by
    exact SphereShape.powerIntegral (by norm_num) |>.trans (by norm_num)
  rw [E]
  simp [mu,SphereShape.mu,Real.volume_Ioo]
  <;>norm_num
theorem exact_BF_error {x:ℝ}(hx:0<x)(hx1:x<1):
    0 ≤ integralMode (1/2) 0 (1-x)-(∫u,refLayer x u ∂mu) ∧
    integralMode (1/2) 0 (1-x)-(∫u,refLayer x u ∂mu)≤6:=by
  have I:Integrable (bfKernel x) mu:=kernel_integrable (by norm_num) (by norm_num) (by linarith) _
  have R:=refLayer_integrable hx
  have J:Integrable (fun u=>bfKernel x u-refLayer x u) mu:=I.sub R
  have e:(∫u,bfKernel x u-refLayer x u ∂mu)=
    integralMode (1/2) 0 (1-x)-(∫u,refLayer x u ∂mu):=integral_sub I R
  rw [←e,←exact_errorBound_integral]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact (uniform_BF_difference hx hu).1
  · apply integral_mono_ae J errorBound_integrable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact (uniform_BF_difference hx hu).2
theorem exact_BF_log:
    Tendsto (fun x=>integralMode (1/2) 0 (1-x)/(-log x)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have L:Tendsto (fun x:ℝ=>-log x) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have F:Tendsto (fun x:ℝ=>2*log (1+sqrt (1+x))) (𝓝[>] 0) (𝓝 (2*log 2)):=by
    have C:ContinuousAt (fun x:ℝ=>2*log (1+sqrt (1+x))) 0:=by fun_prop (disch:=norm_num)
    have h:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    norm_num at h ⊢
    exact h
  have M:Tendsto (fun x:ℝ=>2*log (1+sqrt (1+x))/(-log x)) (𝓝[>] 0) (𝓝 0):=
    F.div_atTop L
  have U:Tendsto (fun x:ℝ=>6/(-log x)) (𝓝[>] 0) (𝓝 0):=L.const_div_atTop _
  have Z:Tendsto (fun x:ℝ=>(integralMode (1/2) 0 (1-x)-(∫u,refLayer x u ∂mu))/(-log x))
    (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero' _ _ U
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
        with x hx hx1
      exact div_nonneg (exact_BF_error hx hx1).1 (neg_nonneg.mpr (log_neg hx hx1).le)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
        with x hx hx1
      exact div_le_div_of_nonneg_right (exact_BF_error hx hx1).2 (neg_nonneg.mpr (log_neg hx hx1).le)
  have T:=(Z.add M).const_add 1
  norm_num at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with x hx hx1
  rw [exact_refIntegral hx]
  ring_nf
  rw [mul_inv_cancel₀ (log_neg (show 0<x from hx) (show x<1 from hx1)).ne] <;>ring
theorem actual_BF_normalized_log:
    Tendsto (fun x=>profile (1/2) x/(x^(1/2:ℝ)*(-log x))) (𝓝[>] (0:ℝ)) (𝓝 (1/π)):=by
  have E:normBeta (1/2)=π:=by
    unfold normBeta
    rw [show (1:ℝ)-1/2=1/2 by norm_num,Gamma_one_half_eq,←pow_two,sq_sqrt pi_pos.le]
  have L:=exact_BF_log.div_const π
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  unfold profile gauss
  rw [E]
  field_simp [pi_pos.ne',(rpow_pos_of_pos (show 0<x from hx) _).ne']
  <;>ring
#print axioms exact_refIntegral
#print axioms exact_BF_error
#print axioms exact_BF_log
#print axioms actual_BF_normalized_log
end AdS5CFT4.Gauge.MassThermal
