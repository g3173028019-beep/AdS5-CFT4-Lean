import AdS5CFT4.Protected.GlobalHKLLBoostAngularFourier
import AdS5CFT4.Protected.GlobalHKLLBoostNullTime
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real MeasureTheory
open AdS5CFT4.Perturbative.AdjointRegge (point diskLog coeff point_ne_pole)
open AdS5CFT4.Protected.GlobalCylinder (int_cos_zero)
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi)
open scoped Interval
lemma disk_cont{r:ℝ}(R:0≤r)(H:r<1):Continuous (diskLog r):=by
 unfold diskLog;apply Continuous.log
 · unfold point;fun_prop
 · intro θ;exact pow_ne_zero _ (norm_ne_zero_iff.mpr (point_ne_pole R H θ))
lemma pair_cont{r:ℝ}(R:0≤r)(H:r<1)(t:ℝ):Continuous (pairLog r t):=by
 unfold pairLog
 exact (((disk_cont R H).comp (continuous_id.sub continuous_const)).add ((disk_cont R H).comp (continuous_id.neg.sub continuous_const))).div_const _
def logCosProj(a t:ℝ)(l:ℕ):ℝ:=∫θ in (0:ℝ)..π,log (boostLambda a t θ)*cos ((l:ℝ)*θ)
def logBand(a:ℝ)(l:ℕ):ℝ:=if l=0 then log (boostA a) else coeff (boostR a) (l-1)
def logBand₂(a:ℝ)(l:ℕ):ℝ:= -coeff (boostR a) (l+1)
lemma logcos_projection{a:ℝ}(ha:0≤a)(t:ℝ)(l:ℕ):logCosProj a t l=π*logBand a l*cos ((l:ℝ)*t):=by
 have R:=boostR_range ha
 have E:(fun θ=>log (boostLambda a t θ)*cos ((l:ℝ)*θ))=fun θ=>log (boostA a)*cos ((l:ℝ)*θ)+pairLog (boostR a) t θ*cos ((l:ℝ)*θ):=by funext θ;rw [actual_boost_log ha,add_mul]
 have C:Continuous (fun θ:ℝ=>cos ((l:ℝ)*θ)):=by fun_prop
 unfold logCosProj
 have I1:IntervalIntegrable (fun θ=>log (boostA a)*cos ((l:ℝ)*θ)) volume 0 π:=by apply Continuous.intervalIntegrable;fun_prop
 have I2:IntervalIntegrable (fun θ=>pairLog (boostR a) t θ*cos ((l:ℝ)*θ)) volume 0 π:=by apply Continuous.intervalIntegrable;exact (pair_cont R.1 R.2 t).mul C
 rw [E,intervalIntegral.integral_add I1 I2,intervalIntegral.integral_const_mul,actual_pair_projection R.1 R.2]
 unfold logBand
 by_cases h:l=0
 · subst l;simp [intervalIntegral.integral_const,smul_eq_mul] <;>ring
 · rw [if_neg h,if_neg h]
   have Z:=int_cos_zero (l:ℤ) (by exact_mod_cast h)
   push_cast at Z;rw [Z,mul_zero,zero_add]
/-- The normalized true S³ zonal projection of logλ. -/
def logAngular(a t:ℝ)(l:ℕ):ℝ:=(2/π)*(∫θ in (0:ℝ)..π,log (boostLambda a t θ)*sin θ*sin ((l+1:ℝ)*θ))
theorem actual_log_angular_band{a:ℝ}(ha:0≤a)(t:ℝ)(l:ℕ):
 logAngular a t l=logBand a l*cos ((l:ℝ)*t)+logBand₂ a l*cos ((l+2:ℕ)*t):=by
 have R:=boostR_range ha
 have L:Continuous (fun θ:ℝ=>log (boostLambda a t θ)):=by
  have E:(fun θ=>log (boostLambda a t θ))=fun θ=>log (boostA a)+pairLog (boostR a) t θ:=by funext θ;exact actual_boost_log ha t θ
  rw [E];exact continuous_const.add (pair_cont R.1 R.2 t)
 have C (k:ℕ):Continuous (fun θ:ℝ=>log (boostLambda a t θ)*cos ((k:ℝ)*θ)):=L.mul (by fun_prop)
 have E:(fun θ=>log (boostLambda a t θ)*sin θ*sin ((l+1:ℝ)*θ))=
   fun θ=>(log (boostLambda a t θ)*cos ((l:ℝ)*θ)-log (boostLambda a t θ)*cos ((l+2:ℕ)*θ))/2:=by
  funext θ
  rw [show (l:ℝ)*θ=(l+1)*θ-θ by ring,show ((l+2:ℕ):ℝ)*θ=(l+1)*θ+θ by push_cast;ring,cos_sub,cos_add];ring
 unfold logAngular
 rw [E,intervalIntegral.integral_div,intervalIntegral.integral_sub ((C l).intervalIntegrable _ _) ((C (l+2)).intervalIntegrable _ _),←logCosProj,←logCosProj,logcos_projection ha,logcos_projection ha]
 have K:logBand a (l+2)= -logBand₂ a l:=by unfold logBand logBand₂;simp [show l+2≠0 by omega,show l+2-1=l+1 by omega]
 rw [K];field_simp [Real.pi_ne_zero] <;>ring
/-- The actual projected logarithm of the conformal factor adds no normalizable mode response. -/
theorem actual_log_shift_cos_zero{a:ℝ}(ha:0≤a)(k l n:ℕ):
 (∫t in lo..hi,cos t^k*logAngular a t l*cos (longFreq k l n*t))=0:=by
 have E:(fun t=>cos t^k*logAngular a t l*cos (longFreq k l n*t))=fun t=>logBand a l*(cos t^k*cos (lowFreq l 0*t)*cos (longFreq k l n*t))+logBand₂ a l*(cos t^k*cos (lowFreq l 1*t)*cos (longFreq k l n*t)):=by
  funext t;rw [actual_log_angular_band ha];unfold lowFreq;push_cast;ring
 rw [E,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,actual_low_cos_null k l n 0 (by decide),actual_low_cos_null k l n 1 (by decide),mul_zero,mul_zero,add_zero]
theorem actual_log_shift_sin_zero{a:ℝ}(ha:0≤a)(k l n:ℕ):
 (∫t in lo..hi,cos t^k*logAngular a t l*sin (longFreq k l n*t))=0:=by
 have E:(fun t=>cos t^k*logAngular a t l*sin (longFreq k l n*t))=fun t=>logBand a l*(cos t^k*cos (lowFreq l 0*t)*sin (longFreq k l n*t))+logBand₂ a l*(cos t^k*cos (lowFreq l 1*t)*sin (longFreq k l n*t)):=by
  funext t;rw [actual_log_angular_band ha];unfold lowFreq;push_cast;ring
 rw [E,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,actual_low_sin_null,actual_low_sin_null,mul_zero,mul_zero,add_zero]
#print axioms actual_log_angular_band
#print axioms actual_log_shift_cos_zero
#print axioms actual_log_shift_sin_zero
end AdS5CFT4.Protected.GlobalKKHKLL
