import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.RealDeriv

/-! # Holomorphic extension of a real analytic frequency germ

The complex extension is made from the same scalar Taylor coefficients,
with no decrease of convergence radius. This allows complexifying the
actual sourced real-Laplace response without postulating a retarded pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.Frequency
open Real Complex Set Filter FormalMultilinearSeries
open scoped Topology

theorem extend_germ {f : ℝ→ℝ} {l : ℝ} (a : AnalyticAt ℝ f l) :
    ∃ F : ℂ→ℂ,AnalyticAt ℂ F (l:ℂ) ∧ (fun t : ℝ=>F t) =ᶠ[𝓝 l] (fun t=>(f t:ℂ)) := by
  obtain ⟨p,pa⟩:=a
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n=>(p.coeff n:ℂ))
  have rp : p.radius≤P.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro n;rw [show ‖P n‖=‖(p.coeff n:ℂ)‖ from FormalMultilinearSeries.ofScalars_norm _ _ _,Complex.norm_real]
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have pos : 0<P.radius := pa.radius_pos.trans_le rp
  have hc := P.hasFPowerSeriesOnBall pos
  refine ⟨fun z=> P.sum (z-l),?_,?_⟩
  · have c : AnalyticAt ℂ P.sum ((l:ℂ)-l) := by simpa using hc.analyticAt
    have d : AnalyticAt ℂ (fun z : ℂ=>z-(l:ℂ)) (l:ℂ) := by fun_prop
    change AnalyticAt ℂ (P.sum ∘ (fun z : ℂ=>z-(l:ℂ))) (l:ℂ)
    exact AnalyticAt.comp (f:=fun z : ℂ=>z-(l:ℂ)) c d
  · filter_upwards [pa.eventually_hasSum_sub] with t ht
    have h := Complex.ofRealCLM.hasSum ht
    change P.sum ((t:ℂ)-l)=(f t:ℂ)
    rw [FormalMultilinearSeries.sum];apply HasSum.tsum_eq
    convert h using 1
    · funext n;rw [FormalMultilinearSeries.ofScalars_apply_eq,FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      simp [smul_eq_mul,mul_comm]
    · rfl

end AdS5CFT4.Gauge.Frequency
