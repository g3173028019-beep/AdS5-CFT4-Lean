import AdS5CFT4.Moduli.CoulombComptonPhaseSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual tree differential and integrated low-frequency scalar
Thomson cross section; the azimuth-independent phase space is
integrated over the genuine solid-angle sinθ dθ dφ weight. The
continuous nonnegative-frequency extension controls the soft limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Filter Set MeasureTheory
open scoped Topology Interval

def softRatio(M ω θ:ℝ):ℝ:=M/(M+max ω 0*(1-cos θ))
def differential(e M ω θ:ℝ):ℝ:=
    (softRatio M ω θ)^2*e^4/(32*Real.pi^2*M^2)*(1+cos θ^2)
def totalCrossSection(e M ω:ℝ):ℝ:=
    2*Real.pi*(∫θ in (0:ℝ)..Real.pi,sin θ*differential e M ω θ)

theorem exact_differential {M ω:ℝ}(Mp:0<M)(wp:0<ω)(e θ:ℝ):
    phaseSpaceLab e M ω θ=differential e M ω θ:=by
  rw [actual_lab_phase_space Mp wp e θ]
  unfold differential softRatio recoil
  rw [max_eq_left wp.le]
  have h:0<M+ω*(1-cos θ):=add_pos_of_pos_of_nonneg Mp
    (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ)))
  field_simp [Mp.ne',wp.ne',pi_ne_zero,h.ne'] <;>ring

theorem actual_totalCross_cont {M:ℝ}(Mp:0<M)(e:ℝ):
    Continuous (totalCrossSection e M):=by
  unfold totalCrossSection
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have C:Continuous (fun p:ℝ×ℝ=>M+max p.1 0*(1-cos p.2)):=by fun_prop
  have R:Continuous (fun p:ℝ×ℝ=>softRatio M p.1 p.2):=
    (continuous_const (y:=M)).div C (fun p=>ne_of_gt (add_pos_of_pos_of_nonneg Mp
      (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (cos_le_one p.2)))))
  unfold differential
  exact (by fun_prop : Continuous (fun p:ℝ×ℝ=>sin p.2)).mul
    ((((R.pow 2).mul continuous_const).div_const (32*Real.pi^2*M^2)).mul
      (by fun_prop : Continuous (fun p:ℝ×ℝ=>1+cos p.2^2)))

theorem genuine_solid_angle:
    (∫θ in (0:ℝ)..Real.pi,sin θ*(1+(cos θ)^2))=8/3:=by
  let F:ℝ→ℝ:=fun θ=> -cos θ-(cos θ)^3/3
  have D(θ:ℝ):HasDerivAt F (sin θ*(1+(cos θ)^2)) θ:=by
    apply ((Real.hasDerivAt_cos θ).neg.sub (((Real.hasDerivAt_cos θ).pow 3).div_const 3)).congr_deriv
    norm_num;ring
  have C:Continuous (fun θ=>sin θ*(1+(cos θ)^2)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ) (C.intervalIntegrable _ _)]
  norm_num [F,cos_pi]

theorem exact_Thomson_total {M:ℝ}(Mp:0<M)(e:ℝ):
    totalCrossSection e M 0=e^4/(6*Real.pi*M^2):=by
  unfold totalCrossSection
  have D:∀θ:ℝ,differential e M 0 θ=e^4/(32*Real.pi^2*M^2)*(1+cos θ^2):=by
    intro θ;unfold differential softRatio
    simp [Mp.ne']
  simp_rw [D]
  rw [show (fun θ:ℝ=>sin θ*(e^4/(32*Real.pi^2*M^2)*(1+cos θ^2)))=
    (fun θ:ℝ=>e^4/(32*Real.pi^2*M^2)*(sin θ*(1+cos θ^2))) by funext θ;ring,
    intervalIntegral.integral_const_mul,genuine_solid_angle]
  field_simp [Mp.ne',pi_ne_zero] <;>ring

theorem total_low_energy_limit {M:ℝ}(Mp:0<M)(e:ℝ):
    Tendsto (fun ω=>2*Real.pi*(∫θ in (0:ℝ)..Real.pi,sin θ*phaseSpaceLab e M ω θ))
      (𝓝[>] 0) (𝓝 (e^4/(6*Real.pi*M^2))):=by
  have C:=actual_totalCross_cont Mp e
  have L:Tendsto (totalCrossSection e M) (𝓝[>] (0:ℝ)) (𝓝 (e^4/(6*Real.pi*M^2))):=by
    rw [←exact_Thomson_total Mp e]
    exact (C.continuousAt (x:=0)).continuousWithinAt.tendsto
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with ω (wp:0<ω)
  unfold totalCrossSection
  simp_rw [exact_differential Mp wp e]

/-- With alpha defined by the actually normalized unit electric
charge, the familiar total scalar Thomson coefficient is recovered. -/
theorem Thomson_alpha_form {M:ℝ}(Mp:0<M)(e:ℝ):
    e^4/(6*Real.pi*M^2)=8*Real.pi*(e^2/(4*Real.pi))^2/(3*M^2):=by
  field_simp [Mp.ne',pi_ne_zero];ring
#print axioms exact_differential
#print axioms genuine_solid_angle
#print axioms total_low_energy_limit
#print axioms Thomson_alpha_form
end AdS5CFT4.Moduli.ScalarPhoton
