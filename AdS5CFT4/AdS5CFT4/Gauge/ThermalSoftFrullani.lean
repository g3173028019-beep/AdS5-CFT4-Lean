import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
/-! Actual finite soft sunset subtraction. Derive Frullani's logarithm
by absolute Fubini of the true positive exponential mass-parameter integral.
The separately logarithmically divergent individual sunset integrals are
never evaluated as finite integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalSoft
open Real Set MeasureTheory Filter
open scoped Interval

def diffWeight(a b r:ℝ):ℝ:=(exp (-a*r)-exp (-b*r))/r

theorem mass_integral (a b:ℝ){r:ℝ}(h:0<r):
    (∫t in a..b,exp (-t*r))=diffWeight a b r:=by
  have D(t:ℝ):HasDerivAt (fun x=> -exp (-x*r)/r) (exp (-t*r)) t:=by
    have Q:=(((hasDerivAt_id' t).neg.mul_const r).exp.neg).div_const r
    convert Q using 1
    change exp (-t*r)= -(exp (-t*r)*(-1*r))/r;field_simp [h.ne'] <;>ring
  have C:Continuous (fun t:ℝ=>exp (-t*r)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (C.intervalIntegrable ..)]
  unfold diffWeight;ring

theorem fubini_integrable {a b:ℝ}(ap:0<a):Integrable (fun z:ℝ×ℝ=>exp (-z.1*z.2))
    ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) :=by
  have C:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioc a b):=continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have E:IntegrableOn (fun r:ℝ=>exp (-a*r)) (Ioi 0):=integrableOn_exp_mul_Ioi (neg_neg_of_pos ap) 0
  apply (C.mul_prod E).mono'
  · exact (show Continuous (fun z:ℝ×ℝ=>exp (-z.1*z.2)) by fun_prop).aestronglyMeasurable
  · have P:∀ᵐ z:ℝ×ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))),
        z∈Ioc a b×ˢ Ioi 0:=by
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)
    filter_upwards [P] with z hz
    change ‖exp (-z.1*z.2)‖≤1*exp (-a*z.2)
    rw [norm_of_nonneg (exp_pos _).le,one_mul,exp_le_exp]
    simpa only [neg_mul] using (neg_le_neg (mul_le_mul_of_nonneg_right hz.1.1.le hz.2.le))

theorem frullani_ordered {a b:ℝ}(ap:0<a)(h:a≤b):
    IntegrableOn (diffWeight a b) (Ioi 0) ∧ (∫r in Ioi (0:ℝ),diffWeight a b r)=log (b/a):=by
  have I:=fubini_integrable (b:=b) ap
  have H(r:ℝ)(rp:0<r):diffWeight a b r=∫t in Ioc a b,exp (-t*r):=by
    rw [←mass_integral a b rp,intervalIntegral.integral_of_le h]
  have A:(diffWeight a b) =ᵐ[volume.restrict (Ioi 0)] (fun r=>∫t in Ioc a b,exp (-t*r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr;exact H r hr
  refine ⟨I.integral_prod_right.congr A.symm,?_⟩
  rw [integral_congr_ae A,←integral_integral_swap (f:=fun t r=>exp (-t*r)) I]
  have E:(∫t in Ioc a b,∫r in Ioi (0:ℝ),exp (-t*r))=∫t in Ioc a b,t⁻¹:=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change (∫r in Ioi (0:ℝ),exp (-t*r))=t⁻¹
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (ap.trans ht.1)),mul_zero,exp_zero]
    ring
  rw [E,←intervalIntegral.integral_of_le h,integral_inv_of_pos ap (ap.trans_le h)]

theorem frullani {a b:ℝ}(ap:0<a)(bp:0<b):
    IntegrableOn (diffWeight a b) (Ioi 0) ∧ (∫r in Ioi (0:ℝ),diffWeight a b r)=log (b/a):=by
  by_cases h:a≤b
  · exact frullani_ordered ap h
  · obtain ⟨I,E⟩:=frullani_ordered bp (le_of_not_ge h)
    have F:diffWeight a b=fun r=> -(diffWeight b a r):=by funext r;unfold diffWeight;ring
    rw [F,integral_neg,E,log_div ap.ne' bp.ne',log_div bp.ne' ap.ne']
    exact ⟨I.neg,by ring⟩
#print axioms fubini_integrable
#print axioms frullani
end AdS5CFT4.Gauge.ThermalSoft
