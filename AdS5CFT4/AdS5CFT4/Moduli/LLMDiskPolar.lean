import AdS5CFT4.Moduli.LLMBlackWhiteBoundary
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral

/-! Genuine Cartesian Lebesgue disk convolution in the LLM plane,
including its polar Jacobian, angular period and shifted centre. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Set Filter Metric MeasureTheory Real
open scoped Topology
def polarPoint(s θ:ℝ):ℂ:=(s:ℂ)*((cos θ:ℂ)+(sin θ:ℂ)*Complex.I)
theorem polar_cont:Continuous (fun p:ℝ×ℝ↦polarPoint p.1 p.2):=by unfold polarPoint;fun_prop
theorem polar_period (s:ℝ):Function.Periodic (polarPoint s) (2*π):=by
  intro θ;unfold polarPoint;simp only [cos_add_two_pi,sin_add_two_pi]
/-- Open/closed endpoints of the polar chart and the seam have zero measure. -/
theorem polar_disk (f:ℂ→ℝ)(hf:Continuous f){R:ℝ}(hp:0≤R):
    (∫w in ball (0:ℂ) R,f w)=∫s in 0..R,s*(∫θ in 0..2*π,f (polarPoint s θ)):=by
  let J:=fun p:ℝ×ℝ↦p.1*f (polarPoint p.1 p.2)
  let box:=Ioo (0:ℝ) R ×ˢ Ioo (-π) π
  let big:=Icc (0:ℝ) R ×ˢ Icc (-π) π
  have c:Continuous J:=continuous_fst.mul (hf.comp polar_cont)
  have mb:MeasurableSet box:=measurableSet_Ioo.prod measurableSet_Ioo
  have sub:box⊆big:=Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have integ:IntegrableOn J box (volume.prod volume):=by
    rw [←Measure.volume_eq_prod];exact (c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set sub
  have bsub:box⊆polarCoord.target:=by rw [polarCoord_target];exact Set.prod_mono (fun _ h↦h.1) Subset.rfl
  rw [←integral_indicator measurableSet_ball,←Complex.integral_comp_polarCoord_symm]
  calc
    _=∫p in polarCoord.target,box.indicator J p:=by
      apply setIntegral_congr_fun (by rw [polarCoord_target];exact measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp'
      rw [polarCoord_target] at hp'
      have pr:0<p.1:=hp'.1
      have angle:=hp'.2
      have mem:Complex.polarCoord.symm p∈ball (0:ℂ) R ↔p.1<R:=by
        simp only [Metric.mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos pr]
      dsimp only
      by_cases l:p.1<R
      · rw [indicator_of_mem (mem.mpr l),indicator_of_mem (show p∈box from ⟨⟨pr,l⟩,angle⟩)]
        simp only [J,Complex.polarCoord_symm_apply,smul_eq_mul,polarPoint]
      · rw [indicator_of_notMem (fun hh↦l (mem.mp hh)),indicator_of_notMem (show p∉box from fun hh↦l hh.1.2),smul_zero]
    _=∫p in box,J p:=by rw [setIntegral_indicator mb,inter_eq_right.mpr bsub]
    _=∫s in Ioo (0:ℝ) R,∫θ in Ioo (-π) π,J (s,θ):=by
      rw [Measure.volume_eq_prod]; exact setIntegral_prod J integ
    _=∫s in 0..R,∫θ in (-π)..π,J (s,θ):=by
      rw [intervalIntegral.integral_of_le hp,setIntegral_congr_set Ioo_ae_eq_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc;intro s hs;dsimp only
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),setIntegral_congr_set Ioo_ae_eq_Ioc]
    _=∫s in 0..R,s*(∫θ in 0..2*π,f (polarPoint s θ)):=by
      apply intervalIntegral.integral_congr;intro s hs
      simp only [J];rw [intervalIntegral.integral_const_mul]
      congr 1
      have per:Function.Periodic (fun θ↦f (polarPoint s θ)) (2*π):=fun θ↦congrArg f (polar_period s θ)
      simpa only [show -π+2*π=π by ring,zero_add] using per.intervalIntegral_add_eq (-π) 0

theorem filling_original {D:Set ℂ}(hD:MeasurableSet D)(w:ℂ)(y:ℝ):
    filling D w y=∫p in D,K y (w-p) :=by
  rw [filling,←integral_indicator (seen_meas hD w),←integral_indicator hD]
  rw [←integral_sub_left_eq_self ((seen D w).indicator (K y)) volume w]
  apply integral_congr_ae;filter_upwards with p
  by_cases hp:p∈D
  · rw [indicator_of_mem hp,indicator_of_mem (show w-p∈seen D w by simpa [seen] using hp)]
  · rw [indicator_of_notMem hp,indicator_of_notMem (show w-p∉seen D w by simpa [seen] using hp)]
#print axioms polar_disk
#print axioms filling_original
end AdS5CFT4.Moduli.LLM
