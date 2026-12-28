import AdS5CFT4.Gauge.ShearRealJostKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Bounded actual regularized horizon integrals.
No continuity of the oscillating phase at the horizon is assumed.
Its norm is one and the adjacent shrinking tail integral vanishes. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open scoped Topology
def amp (B:Band) (U:S) (t:ℝ):ℂ:=(dens B t:ℂ)*extn U t
def osc (ω:ℝ) (B:Band) (U:S) (t:ℝ):ℂ:=phase ω B t*amp B U t
def cap (B:Band) (U:S):ℝ:=24*width B*‖U‖
theorem cap_nonneg (B:Band) (U:S):0≤cap B U:=mul_nonneg (mul_nonneg (by norm_num) (width_pos B).le) (norm_nonneg _)
theorem amp_cont (B:Band) (U:S):Continuous (amp B U):=(Complex.continuous_ofReal.comp (density_cont B)).mul (ext_cont U)
theorem amp_bound (B:Band) (U:S) (t:ℝ):‖amp B U t‖≤cap B U:=by
  unfold amp cap extn
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density B t).1]
  exact mul_le_mul (density B t).2 (U.norm_coe_le_norm (clip t)) (norm_nonneg _) (mul_nonneg (by norm_num) (width_pos B).le)
theorem osc_bound (ω:ℝ) (B:Band) (U:S) (t:ℝ):‖osc ω B U t‖≤cap B U:=by
  unfold osc;rw [norm_mul,phase_norm,one_mul];exact amp_bound B U t
theorem osc_measurable (ω:ℝ) (B:Band) (U:S):Measurable (osc ω B U):=(phase_measurable ω B).mul (amp_cont B U).measurable
theorem band_phase_cont {t:ℝ} (h:t<1) (ω:ℝ) (B:Band):ContinuousAt (phase ω B) t:=by
  have p:=rad_interior B h
  have c:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp (rad_cont B).continuousAt
  unfold phase
  exact Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp (c.const_mul ω)).mul continuousAt_const)
theorem osc_contAt {t:ℝ} (h:t<1) (ω:ℝ) (B:Band) (U:S):ContinuousAt (osc ω B U) t:=(band_phase_cont h ω B).mul (amp_cont B U).continuousAt
def tail (F:ℝ→ℂ) (t:ℝ):ℂ:=∫ y in t..1,F y
theorem tail_end (F:ℝ→ℂ):tail F 1=0:=by simp [tail]
theorem bounded_integrable {F:ℝ→ℂ} {K:ℝ} (M:Measurable F) (h:∀t,‖F t‖≤K) (x y:ℝ):
    IntegrableOn F (uIcc x y):=by
  have C:IntegrableOn (fun _:ℝ=>K) (uIcc x y):=integrableOn_const (by unfold uIcc;exact measure_Icc_lt_top.ne)
  exact C.mono' M.aestronglyMeasurable (Eventually.of_forall h)
theorem bounded_interval {F:ℝ→ℂ} {K:ℝ} (M:Measurable F) (h:∀t,‖F t‖≤K) (x y:ℝ):
    IntervalIntegrable F volume x y:=(bounded_integrable M h x y).intervalIntegrable
theorem tail_cont {F:ℝ→ℂ} {K:ℝ} (M:Measurable F) (h:∀t,‖F t‖≤K):
    ContinuousOn (tail F) (Icc (0:ℝ) 1):=by
  rw [←uIcc_of_le zero_le_one]
  exact intervalIntegral.continuousOn_primitive_interval_left (bounded_integrable M h 0 1)
theorem tail_bound {F:ℝ→ℂ} {K t:ℝ} (ht:t≤1) (h:∀x,‖F x‖≤K):
    ‖tail F t‖≤K*(1-t):=by
  have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=1) (f:=F) (fun x _=>h x)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at A
  exact A
theorem tail_d {F:ℝ→ℂ} {K t:ℝ} (M:Measurable F) (h:∀x,‖F x‖≤K) (C:ContinuousAt F t):
    HasDerivAt (tail F) (-F t) t:=
  intervalIntegral.integral_hasDerivAt_left (bounded_interval M h t 1) M.stronglyMeasurable.stronglyMeasurableAtFilter C
theorem phase_tail_cont {F:ℝ→ℂ} {K:ℝ} (M:Measurable F) (h:∀x,‖F x‖≤K) (ω:ℝ) (B:Band):
    ContinuousOn (fun t=>phase ω B t*tail F t) (Icc (0:ℝ) 1):=by
  have C:=tail_cont M h
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · subst t
    change Tendsto (fun t=>phase ω B t*tail F t) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (phase ω B 1*tail F 1))
    rw [tail_end,mul_zero]
    have H: Tendsto (fun t=>tail F t) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0):=by simpa only [tail_end] using (C 1 (by norm_num)).tendsto
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    convert H.norm using 1
    · funext x;simp only [sub_zero,norm_mul,phase_norm,one_mul]
    · simp
  · exact (band_phase_cont e ω B).continuousWithinAt.mul (C t ht)
theorem amp_sub (B:Band) (U V:S) (t:ℝ):amp B (U-V) t=amp B U t-amp B V t:=by
  unfold amp extn;change (dens B t:ℂ)*(U (clip t)-V (clip t))=_;ring
theorem osc_sub (ω:ℝ) (B:Band) (U V:S) (t:ℝ):osc ω B (U-V) t=osc ω B U t-osc ω B V t:=by unfold osc;rw [amp_sub];ring
theorem amp_tail_sub (B:Band) (U V:S) (t:ℝ):tail (amp B (U-V)) t=tail (amp B U) t-tail (amp B V) t:=by
  unfold tail
  simp_rw [amp_sub]
  exact intervalIntegral.integral_sub ((amp_cont B U).intervalIntegrable ..) ((amp_cont B V).intervalIntegrable ..)
theorem osc_tail_sub (ω:ℝ) (B:Band) (U V:S) (t:ℝ):tail (osc ω B (U-V)) t=tail (osc ω B U) t-tail (osc ω B V) t:=by
  unfold tail
  simp_rw [osc_sub]
  exact intervalIntegral.integral_sub (bounded_interval (osc_measurable ω B U) (osc_bound ω B U) ..)
    (bounded_interval (osc_measurable ω B V) (osc_bound ω B V) ..)
#print axioms phase_tail_cont
#print axioms tail_d
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

