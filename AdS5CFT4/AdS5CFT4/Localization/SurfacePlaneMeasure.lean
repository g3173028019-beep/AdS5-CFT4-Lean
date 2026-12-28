import Mathlib
/-! # From the Cartesian probe vertex to circle averages with its full Jacobian
This is used after translating the center of the propagator. No factor
of r or sphere volume is suppressed, and Fubini needs a real L¹ proof. -/
open MeasureTheory Set Real Complex
open scoped Interval Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfacePlaneMeasure
def radial (f:ℂ→ℂ) (p:ℝ×ℝ):=p.1 • f (Complex.polarCoord.symm p)
theorem circle (f:ℂ→ℂ) (r:ℝ):
    (∫θ in Ioo (-π) π,f (circleMap 0 r θ))=(2*π) • circleAverage f 0 r := by
  rw [circleAverage,smul_smul,mul_inv_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero),one_smul]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have per:Function.Periodic (fun θ ↦f (circleMap 0 r θ)) (2*π) := fun θ ↦congrArg f (periodic_circleMap 0 r θ)
  simpa only [show -π+2*π=π by ring,zero_add] using per.intervalIntegral_add_eq (-π) 0
theorem chart (p:ℝ×ℝ):Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
theorem decompose (f:ℂ→ℂ) (M:Measurable f) (F:Integrable f):
    (∫w:ℂ,f w)=∫r in Ioi (0:ℝ),(r*(2*π)) • circleAverage f 0 r := by
  have MJ:Measurable (radial f):=by
    unfold radial
    simp_rw [chart,circleMap_zero];fun_prop
  have I:IntegrableOn (radial f) polarCoord.target := by
    refine ⟨MJ.aestronglyMeasurable,?_⟩
    have K:=F.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at K ⊢
    rw [←Complex.lintegral_comp_polarCoord_symm] at K
    apply lt_of_eq_of_lt _ K
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet;intro p hp
    rw [polarCoord_target] at hp
    simp only [radial,eNorm_smul,Real.eNorm_eq_ofReal hp.1.out.le,smul_eq_mul]
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  change (∫p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,radial f p)=_
  rw [Measure.volume_eq_prod,setIntegral_prod (radial f) (by simpa [←Measure.volume_eq_prod,←polarCoord_target] using I)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
  simp only [radial,chart,integral_smul,circle,smul_smul]
#print axioms decompose
end AdS5CFT4.Localization.SurfacePlaneMeasure

