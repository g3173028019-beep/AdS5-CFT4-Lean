import AdS5CFT4.Moduli.SchwingerFreeBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine parameter continuity of the varying radial cutoff
integral. First carry it to a fixed unit interval by the real
Lebesgue interval substitution, then use a local compact bound.
No differentiation under a discontinuous moving indicator. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem continuous_parameter_integral {Z:Type*}[TopologicalSpace Z][WeaklyLocallyCompactSpace Z][FirstCountableTopology Z]
    (f:Z×ℝ→ℝ)(hf:Continuous f){a b:ℝ}(ab:a≤b):
    Continuous (fun x:Z=>∫t in a..b,f (x,t)):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨K,Kc,Kh⟩:=exists_compact_mem_nhds x
  obtain ⟨M,HM⟩:BddAbove ((fun y:Z×ℝ=>‖f y‖) '' (K×ˢ Icc a b)):=
    (Kc.prod isCompact_Icc).bddAbove_image hf.norm.continuousOn
  apply intervalIntegral.continuousAt_of_dominated_interval (F:=fun x t=>f (x,t)) (bound:=fun _=>M)
  · exact Eventually.of_forall (fun z=>(hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Kh] with z hz
    filter_upwards with t ht
    rw [uIoc_of_le ab] at ht
    exact HM (mem_image_of_mem _ (show (z,t)∈K×ˢ Icc a b from ⟨hz,⟨ht.1.le,ht.2⟩⟩))
  · exact intervalIntegrable_const
  · filter_upwards with t _
    exact (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem actual_moving_integral (f:ℝ→ℝ)(U:ℝ):
    (∫t in (0:ℝ)..U,f t)=U*(∫v in (0:ℝ)..1,f (U*v)):=by
  have H:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) f U
  simpa only [mul_zero,mul_one,smul_eq_mul] using H.symm

theorem continuous_moving_integral {Z:Type*}[TopologicalSpace Z][WeaklyLocallyCompactSpace Z][FirstCountableTopology Z]
    (f:Z×ℝ→ℝ)(hf:Continuous f)(U:Z→ℝ)(hU:Continuous U):
    Continuous (fun x:Z=>∫t in (0:ℝ)..U x,f (x,t)):=by
  have F:Continuous (fun y:Z×ℝ=>f (y.1,U y.1*y.2)):=
    hf.comp (continuous_fst.prodMk ((hU.comp continuous_fst).mul continuous_snd))
  have C:=continuous_parameter_integral _ F (by norm_num:0≤(1:ℝ))
  have J:(fun x:Z=>∫t in (0:ℝ)..U x,f (x,t))=
      fun x=>U x*(∫v in (0:ℝ)..1,f (x,U x*v)):=by funext x;exact actual_moving_integral _ _
  rw [J]
  exact hU.mul C

#print axioms continuous_parameter_integral
#print axioms actual_moving_integral
#print axioms continuous_moving_integral
end AdS5CFT4.Moduli.SchwingerFree
