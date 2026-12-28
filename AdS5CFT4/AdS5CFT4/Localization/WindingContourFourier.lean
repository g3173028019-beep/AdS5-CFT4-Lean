import AdS5CFT4.Localization.WindingContourSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Genuine circle Fourier projection with all norm integrals summable -/
noncomputable section
open Real Complex MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.HighWinding
def circleZ (r t : ℝ) : ℂ := (r:ℂ)*Complex.exp (I*(t:ℂ))
def wave (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k:ℂ)*I*(t:ℂ))
def cut : Measure ℝ := volume.restrict (Ioc (-π) π)
instance : IsFiniteMeasure cut := by unfold cut; infer_instance
theorem cut_mass : cut univ=ENNReal.ofReal (2*π) := by
  rw [cut,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
  congr 1;ring
@[fun_prop] theorem circleZ_cont (r : ℝ) : Continuous (circleZ r) := by unfold circleZ;fun_prop
@[fun_prop] theorem wave_cont (k : ℤ) : Continuous (wave k) := by unfold wave;fun_prop
theorem circleZ_norm {r : ℝ} (hr : 0≤r) (t : ℝ) : ‖circleZ r t‖=r := by
  simp [circleZ,norm_mul,Real.norm_of_nonneg hr,Complex.norm_exp,Complex.mul_re]
theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖=1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem wave_integral (k : ℤ) :
    (∫t, wave k t ∂cut) = if k=0 then (2*π:ℝ) else 0 := by
  unfold cut
  rw [←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
  by_cases K : k=0
  · subst k
    simp [wave,intervalIntegral.integral_const,Complex.real_smul]
    push_cast
    ring
  · rw [if_neg K]
    unfold wave
    have B : (k:ℂ)*I≠0 := mul_ne_zero (by exact_mod_cast K) I_ne_zero
    rw [integral_exp_mul_complex B]
    have E : Complex.exp ((k:ℂ)*I*(π:ℂ))=Complex.exp ((k:ℂ)*I*((-π:ℝ):ℂ)) := by
      rw [show ((k:ℂ)*I*(π:ℂ))=(k:ℂ)*I*((-π:ℝ):ℂ)+(k:ℂ)*(2*π*I) by push_cast;ring,
        Complex.exp_add,exp_int_mul_two_pi_mul_I,mul_one]
    push_cast at E ⊢
    rw [E,sub_self,zero_div]
def contourMode (c r : ℝ) (n : ℕ) (p : ℕ×ℕ) (t : ℝ) : ℂ :=
  genTerm c (circleZ r t) p * wave (-(n:ℤ)) t
theorem mode_norm {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (n : ℕ) (p : ℕ×ℕ) (t : ℝ) :
    ‖contourMode c r n p t‖=genMajor c r p := by
  rw [contourMode,norm_mul,wave_norm,mul_one,term_norm c hc,circleZ_norm hr]
@[fun_prop] theorem mode_cont (c r : ℝ) (n : ℕ) (p : ℕ×ℕ) :
    Continuous (contourMode c r n p) := by unfold contourMode genTerm;fun_prop
theorem mode_integrable {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (n : ℕ) (p : ℕ×ℕ) :
    Integrable (contourMode c r n p) cut := by
  exact Integrable.mono' (integrable_const (genMajor c r p)) (mode_cont c r n p).aestronglyMeasurable
    (Eventually.of_forall fun t↦le_of_eq (mode_norm hc hr n p t))
theorem norm_integrals_sum {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    Summable (fun p : ℕ×ℕ ↦ ∫t, ‖contourMode c r n p t‖ ∂cut) := by
  simp_rw [mode_norm hc hr n]
  have E (p : ℕ×ℕ) : (∫_t : ℝ, genMajor c r p ∂cut)=(2*π)*genMajor c r p := by
    simp [measureReal_def,cut_mass,pi_pos.le]
  simp_rw [E]
  exact (major_summable hc hr hr').mul_left _
theorem mode_phase (c r : ℝ) (n : ℕ) (p : ℕ×ℕ) (t : ℝ) :
    contourMode c r n p t = (genMajor c r p:ℂ)*wave ((p.1:ℤ)+p.2-n) t := by
  unfold contourMode genTerm circleZ genMajor wave
  rw [mul_pow,←Complex.exp_natCast_mul]
  push_cast
  rw [←mul_assoc _ ((r:ℂ)^(p.1+p.2)) (Complex.exp _),mul_assoc _ (Complex.exp _) (Complex.exp _),←Complex.exp_add]
  congr 1
  congr 1;ring
theorem mode_integral (c r : ℝ) (n : ℕ) (p : ℕ×ℕ) :
    (∫t, contourMode c r n p t ∂cut)=
      if p.1+p.2=n then (2*π:ℂ)*(genMajor c r p:ℂ) else 0 := by
  simp_rw [mode_phase]
  rw [integral_const_mul,wave_integral]
  by_cases H : p.1+p.2=n
  · rw [if_pos H,if_pos (by omega : (p.1:ℤ)+p.2-n=0)];push_cast;ring
  · rw [if_neg H,if_neg (by omega : (p.1:ℤ)+p.2-n≠0)];simp
theorem integrated_series {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    (∫t, (1-circleZ r t)⁻¹^2 * Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t)) * wave (-(n:ℤ)) t ∂cut)
      = ∑' p : ℕ×ℕ, if p.1+p.2=n then (2*π:ℂ)*(genMajor c r p:ℂ) else 0 := by
  have E (t : ℝ) : (∑' p, contourMode c r n p t)=
    (1-circleZ r t)⁻¹^2 * Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t)) * wave (-(n:ℤ)) t := by
    unfold contourMode;rw [tsum_mul_right,generating hc (by rwa [circleZ_norm hr])]
  simp_rw [←E]
  rw [←integral_tsum_of_summable_integral_norm (mode_integrable hc hr n) (norm_integrals_sum hc hr hr' n)]
  simp_rw [mode_integral]
#print axioms integrated_series
end AdS5CFT4.Localization.HighWinding
