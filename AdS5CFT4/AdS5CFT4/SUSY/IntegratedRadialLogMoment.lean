import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual real logarithmic radial moment for arbitrary real E>0,
not just integer block dimensions. The log singularity at r=0 is
integrable against r^(E−1) and evaluated by the monotone power map. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real MeasureTheory Set Filter
open scoped Interval

def logMoment(E r:ℝ):ℝ:=r^(E-1)*(-log r)
lemma actual_log_moment_map{E r:ℝ}(hr:0<r):
 ((fun x:ℝ=>-log x) ∘ (fun x:ℝ=>x^E)) r*(E*r^(E-1))=E^2*logMoment E r:=by
 simp only [logMoment,Function.comp_apply]
 rw [log_rpow hr]
 ring
theorem actual_logMoment(E b:ℝ)(hE:0<E)(hb:0<b):
 IntegrableOn (logMoment E) (Ioc (0:ℝ) b)∧
 (∫r in Ioc 0 b,logMoment E r)=b^E/E*(-log b+1/E):=by
 have C:ContinuousOn (fun r:ℝ=>r^E) [[(0:ℝ),b]]:=(continuous_rpow_const hE.le).continuousOn
 have H:∀r∈Ioo (min (0:ℝ) b) (max 0 b),HasDerivAt (fun r:ℝ=>r^E) (E*r^(E-1)) r:=by
   intro r hr
   rw [min_eq_left hb.le,max_eq_right hb.le] at hr
   exact hasDerivAt_rpow_const (Or.inl hr.1.ne')
 have N:∀r∈Ioo (min (0:ℝ) b) (max 0 b),0≤E*r^(E-1):=by
   intro r hr
   rw [min_eq_left hb.le,max_eq_right hb.le] at hr
   exact mul_nonneg hE.le (rpow_nonneg hr.1.le _)
 have K:IntervalIntegrable (fun r:ℝ=>((fun x:ℝ=>-log x) ∘ (fun x:ℝ=>x^E)) r*(E*r^(E-1))) volume 0 b:=
   (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg C H N).2
     (intervalIntegral.intervalIntegrable_log' (a:=0^E) (b:=b^E)).neg
 have L:IntegrableOn (fun r:ℝ=>E^2*logMoment E r) (Ioc (0:ℝ) b):=
   K.1.congr_fun (fun r hr=>actual_log_moment_map hr.1) measurableSet_Ioc
 have M:IntegrableOn (logMoment E) (Ioc (0:ℝ) b):=by
   have T:=L.const_mul ((E^2)⁻¹)
   have Q:(fun r:ℝ=>(E^2)⁻¹*(E^2*logMoment E r))=logMoment E:=by
     funext r
     field_simp [hE.ne']
   rw [Q] at T
   exact T
 refine ⟨M,?_⟩
 have J:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=fun x:ℝ=>-log x) C H N
 rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_neg,integral_log,
     zero_rpow hE.ne',zero_mul,sub_zero,add_zero] at J
 have Q:(∫r in Ioc 0 b,((fun x:ℝ=>-log x) ∘ (fun x:ℝ=>x^E)) r*(E*r^(E-1)))=
      ∫r in Ioc 0 b,E^2*logMoment E r:=
   setIntegral_congr_fun measurableSet_Ioc (fun r hr=>actual_log_moment_map hr.1)
 rw [Q,integral_const_mul,log_rpow hb] at J
 apply (mul_left_cancel₀ (pow_ne_zero 2 hE.ne'))
 rw [J]
 field_simp [hE.ne'] <;>ring
#print axioms actual_logMoment
end AdS5CFT4.SUSY.IntegratedRadial
