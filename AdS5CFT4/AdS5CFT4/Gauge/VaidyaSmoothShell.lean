import AdS5CFT4.Gauge.VaidyaNullDust
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Smooth positive-energy planar shell, not an assumed delta stress.
Use Mathlib's actual smooth monotone transition on [0,1].
All finite-width metrics solve the actual Einstein-null-dust system;
their total transverse-volume energy injection is independently
computed by the original radial flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real Set Filter MeasureTheory AdS5CFT4.Moduli.Black Ix
open scoped Topology Interval
def shellMass (m₀ m₁ ε t:ℝ):ℝ:=m₀+(m₁-m₀)*Real.smoothTransition (t/ε)
def shellRate (m₀ m₁ ε:ℝ):ℝ→ℝ:=deriv (shellMass m₀ m₁ ε)
theorem shell_smooth (m₀ m₁ ε:ℝ) {n:ℕ∞}:
    ContDiff ℝ n (shellMass m₀ m₁ ε):=by
  unfold shellMass
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)))
theorem shell_jet (m₀ m₁ ε t:ℝ):
    HasDerivAt (shellMass m₀ m₁ ε) (shellRate m₀ m₁ ε t) t:=
  ((shell_smooth (n:=1) m₀ m₁ ε).differentiable (by norm_num) t).hasDerivAt
theorem shellRate_cont (m₀ m₁ ε:ℝ):Continuous (shellRate m₀ m₁ ε):=
  (shell_smooth (n:=1) m₀ m₁ ε).continuous_deriv_one
theorem shell_past {ε:ℝ} (he:0<ε) (m₀ m₁:ℝ) {t:ℝ} (h:t≤0):shellMass m₀ m₁ ε t=m₀:=by
  unfold shellMass
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h he.le)]
  ring
theorem shell_future {ε:ℝ} (he:0<ε) (m₀ m₁:ℝ) {t:ℝ} (h:ε≤t):shellMass m₀ m₁ ε t=m₁:=by
  unfold shellMass
  rw [Real.smoothTransition.one_of_one_le ((one_le_div he).mpr h)]
  ring
theorem shell_monotone {m₀ m₁ ε:ℝ} (he:0<ε) (hm:m₀≤m₁):Monotone (shellMass m₀ m₁ ε):=by
  intro a b ab
  unfold shellMass
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right ab he.le)) (sub_nonneg.mpr hm)) _
theorem shell_positive {m₀ m₁ ε:ℝ} (h₀:0<m₀) (hm:m₀≤m₁) (t:ℝ):0<shellMass m₀ m₁ ε t:=by
  unfold shellMass
  exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg (sub_nonneg.mpr hm) (Real.smoothTransition.nonneg _))
theorem shell_rate_nonneg {m₀ m₁ ε:ℝ} (he:0<ε) (hm:m₀≤m₁) (t:ℝ):0≤shellRate m₀ m₁ ε t:=
  (shell_monotone he hm).deriv_nonneg
theorem shell_rate_past {m₀ m₁ ε t:ℝ} (he:0<ε) (h:t<0):shellRate m₀ m₁ ε t=0:=by
  have E:(shellMass m₀ m₁ ε)=ᶠ[𝓝 t](fun _=>m₀):=by
    filter_upwards [Iio_mem_nhds h] with u hu
    exact shell_past he m₀ m₁ hu.le
  unfold shellRate;rw [E.deriv_eq,deriv_const]
theorem shell_rate_future {m₀ m₁ ε t:ℝ} (he:0<ε) (h:ε<t):shellRate m₀ m₁ ε t=0:=by
  have E:(shellMass m₀ m₁ ε)=ᶠ[𝓝 t](fun _=>m₁):=by
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact shell_future he m₀ m₁ hu.le
  unfold shellRate;rw [E.deriv_eq,deriv_const]
theorem shell_rate_integral {m₀ m₁ ε:ℝ} (he:0<ε):
    (∫ t in (0:ℝ)..ε,shellRate m₀ m₁ ε t)=m₁-m₀:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>shell_jet m₀ m₁ ε t)
    ((shellRate_cont m₀ m₁ ε).intervalIntegrable 0 ε),shell_past he m₀ m₁ le_rfl,shell_future he m₀ m₁ le_rfl]
theorem shell_actual_Einstein_NEC {L G r m₀ m₁ ε:ℝ} (hl:0<L) (hg:0<G) (hr:0<r)
    (he:0<ε) (hm:m₀≤m₁) (t:ℝ):
    (∀a b:Ix,actualRicci L (shellMass m₀ m₁ ε) t r a b-(1/2)*scalarR L (shellMass m₀ m₁ ε) t r*
       dynamicMetric L (shellMass m₀ m₁ ε) t r a b-6/L^2*dynamicMetric L (shellMass m₀ m₁ ε) t r a b=
       8*Real.pi*G*dust L G (shellRate m₀ m₁ ε t) r a b) ∧
    (∀a:Ix→ℝ,pair (dynamicMetric L (shellMass m₀ m₁ ε) t r) a a=0→0≤pair (dust L G (shellRate m₀ m₁ ε t) r) a a):=by
  refine ⟨fun a b=>actual_cosmological_Einstein hl hg hr (shell_jet m₀ m₁ ε) a b,?_⟩
  exact (null_energy_iff hl hg hr _ _).mpr (shell_rate_nonneg he hm t)
theorem actual_shell_flux {L G r m₀ m₁ ε:ℝ} (hl:0<L) (hr:0<r) (he:0<ε):
    (∫ t in (0:ℝ)..ε,incomingPower L G (shellRate m₀ m₁ ε t) r)=energyDensity L G m₁-energyDensity L G m₀:=by
  simp_rw [radial_power hl hr]
  unfold energyDensity
  have A: (fun t=>3*shellRate m₀ m₁ ε t/(16*Real.pi*G*L^5))=
    fun t=>(3/(16*Real.pi*G*L^5))*shellRate m₀ m₁ ε t:=by funext t;ring
  simp_rw [A,intervalIntegral.integral_const_mul]
  rw [shell_rate_integral he];ring
#print axioms shell_rate_integral
#print axioms shell_actual_Einstein_NEC
#print axioms actual_shell_flux
end AdS5CFT4.Gauge.Vaidya
