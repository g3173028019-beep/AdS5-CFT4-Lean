import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Exact Cartesian disk measure, independently of any harmonic kernel.
The polar Jacobian and angular endpoints are the actual Lebesgue
measure, not a normalized angular ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set MeasureTheory
open scoped Topology Interval
def disk(a:ℝ):Set (ℝ×ℝ):={z|z.1^2+z.2^2≤a^2}
def ray(r t:ℝ):ℝ×ℝ:=(r*cos t,r*sin t)
theorem disk_meas(a:ℝ):MeasurableSet (disk a):=by
  have c:Continuous (fun z:ℝ×ℝ=>z.1^2+z.2^2):=by fun_prop
  exact (isClosed_le c continuous_const).measurableSet
theorem true_disk_polar {a:ℝ}(ap:0<a)(f:ℝ×ℝ→ℝ)(c:Continuous f):
    (∫z in disk a,f z)=∫r in (0:ℝ)..a,∫t in -π..π,r*f (ray r t):=by
  let S:=Ioi (0:ℝ) ×ˢ Ioo (-π) π
  let K:=Iic a ×ˢ (univ:Set ℝ)
  let F:=fun p:ℝ×ℝ=>p.1*f (ray p.1 p.2)
  have pset:MeasurableSet S:=measurableSet_Ioi.prod measurableSet_Ioo
  have kset:MeasurableSet K:=measurableSet_Iic.prod MeasurableSet.univ
  have eq(p:ℝ×ℝ)(hp:p∈S):
      p.1 • (disk a).indicator f (polarCoord.symm p)=K.indicator F p:=by
    have rpos:0<p.1:=hp.1
    have u:(p.1*cos p.2)^2+(p.1*sin p.2)^2=p.1^2:=by rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
    have E:polarCoord.symm p∈disk a ↔ p∈K:=by
      change (polarCoord.symm p).1^2+(polarCoord.symm p).2^2≤a^2 ↔ _
      rw [polarCoord_symm_apply];simp only [u,K,mem_prod,mem_Iic,mem_univ,and_true]
      exact (sq_le_sq₀ rpos.le ap.le)
    by_cases e:p∈K
    · rw [indicator_of_mem (E.mpr e),indicator_of_mem e]
      simp [F,ray,polarCoord_symm_apply,smul_eq_mul]
    · rw [indicator_of_notMem (fun h=>e (E.mp h)),indicator_of_notMem e,smul_zero]
  have Sprod:S∩K=Ioc (0:ℝ) a ×ˢ Ioo (-π) π:=by ext z;rcases z with ⟨r,t⟩;simp [S,K,and_assoc,and_left_comm,mem_Ioc] <;>tauto
  have Cf:Continuous F:=by unfold F ray;fun_prop
  have I:IntegrableOn F (Ioc (0:ℝ) a ×ˢ Ioo (-π) π) (volume.prod volume):=by
    apply (Cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  rw [←integral_indicator (disk_meas a),←integral_comp_polarCoord_symm,polarCoord_target]
  change (∫p in S,p.1 • (disk a).indicator f (polarCoord.symm p))=_
  rw [setIntegral_congr_fun pset eq,integral_indicator kset,Measure.restrict_restrict kset]
  rw [inter_comm,Sprod,Measure.volume_eq_prod,setIntegral_prod _ I]
  simp only [F,intervalIntegral.integral_of_le ap.le,intervalIntegral.integral_of_le (show -π≤π by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo]
theorem disk_area {a:ℝ}(ap:0<a):
    (∫_ in disk a,(1:ℝ))=π*a^2:=by
  rw [true_disk_polar ap _ continuous_const]
  change (∫r in (0:ℝ)..a,∫_ in -π..π,r*(1:ℝ))=_
  have e(r:ℝ):(∫_ in -π..π,r*(1:ℝ))=(2*π)*r:=by simp [intervalIntegral.integral_const,smul_eq_mul] <;>ring <;>simp
  have ee:(∫r in (0:ℝ)..a,∫_ in -π..π,r*(1:ℝ))=∫r in (0:ℝ)..a,(2*π)*r:=by
    apply intervalIntegral.integral_congr;intro r _;exact e r
  rw [ee,intervalIntegral.integral_const_mul,integral_id];ring
#print axioms true_disk_polar
#print axioms disk_area
end AdS5CFT4.Moduli.RGWall.Disk
