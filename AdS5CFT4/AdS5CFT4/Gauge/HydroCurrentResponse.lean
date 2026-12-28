import AdS5CFT4.Gauge.HydroCurrentTail
/-! Actual neutral conserved charge/velocity convective current
Kubo tail. Reuse genuine Fubini and generic cosine remainder
envelope, not the stress species weights or damping constants.
Classical KMS susceptibility and convective EFT are explicit
physical inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail.RCurrent
open Real MeasureTheory Set Filter
open scoped Topology
def nonosc(χ w T DR D ω t:ℝ):ℝ:=(cos (ω*t)-1)*tailCoeff χ w T DR D/(t*sqrt t)
theorem current_nonosc_integral {DR D ω:ℝ}(hR:0<DR)(hD:0<D)(hω:0<ω)(χ w T:ℝ):
    IntegrableOn (nonosc χ w T DR D ω) (Ioi 0)∧
    (∫t in Ioi (0:ℝ),nonosc χ w T DR D ω t)=χ*T^2/(3*π^2*w)*subtracted (DR+D) ω:=by
  obtain ⟨I,V⟩:=actual_time_equals_momentum (a:=DR+D) (by positivity) hω
  have E:nonosc χ w T DR D ω=fun t:ℝ=>χ*T^2/(3*π^2*w)*
       ((cos (ω*t)-1)*timeWeight (DR+D) t):=by
    funext t;unfold nonosc tailCoeff timeWeight;ring
  rw [E]
  exact ⟨I.const_mul _,by rw [integral_const_mul,V]⟩
theorem current_correction_measurable(χ w T DR Ds c:ℝ):Measurable (correction χ w T DR Ds c):=by
  unfold correction
  exact (osc_measurable (DR+Ds) c).const_mul _
def fullResponse(χ w T DR D Ds c ω:ℝ):ℝ:=1/T*
    (∫t in Ioi (0:ℝ),(cos (ω*t)-1)*corr χ w T DR D Ds c t)
def conductivityCoeff(χ w T DR D:ℝ):ℝ:= -χ*T/(6*root2*π*w*(DR+D)*sqrt (DR+D))
theorem actual_current_subtracted {χ w T DR D Ds c ω:ℝ}
    (hχ:0≤χ)(hw:0<w)(hT:0<T)(hR:0<DR)(hD:0<D)(hDs:0<Ds)(hc:0<c)(hω:0<ω):
    IntegrableOn (fun t:ℝ=>(cos (ω*t)-1)*corr χ w T DR D Ds c t) (Ioi 0)∧
    fullResponse χ w T DR D Ds c ω=conductivityCoeff χ w T DR D*sqrt ω+
       remainderTransform (correction χ w T DR Ds c) ω/T:=by
  obtain ⟨I1,V1⟩:=current_nonosc_integral hR hD hω χ w T
  have H:=current_remainder_nonneg hχ hw hc T DR Ds
  have B(t:ℝ)(ht:0<t):|correction χ w T DR Ds c t|≤remainderSize χ w T DR Ds c/t^2:=
    true_current_remainder hχ hw hR hDs hc ht T
  obtain ⟨I2,_⟩:=generic_freq_bound (current_correction_measurable χ w T DR Ds c) H hω B
  have E(t:ℝ)(ht:0<t):(cos (ω*t)-1)*corr χ w T DR D Ds c t=
      nonosc χ w T DR D ω t+(cos (ω*t)-1)*correction χ w T DR Ds c t:=by
    rw [actual_current_corr hR hD hDs ht]
    unfold nonosc;ring
  constructor
  · apply (I1.add I2).congr_fun _ measurableSet_Ioi
    intro t ht;exact (E t ht).symm
  · unfold fullResponse
    rw [setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun t ht=>E t ht),
       integral_add I1 I2,V1,(actual_subtracted (by positivity:0<DR+D) hω).2]
    unfold conductivityCoeff remainderTransform
    field_simp [root2_pos.ne',hw.ne',hT.ne',pi_ne_zero,show DR+D≠0 by positivity,
       sqrt_ne_zero'.mpr (by positivity:0<DR+D)] <;>ring
theorem actual_current_nonanalytic {χ w T DR D Ds c:ℝ}
    (hχ:0≤χ)(hw:0<w)(hT:0<T)(hR:0<DR)(hD:0<D)(hDs:0<Ds)(hc:0<c):
    Tendsto (fun ω=>fullResponse χ w T DR D Ds c ω/sqrt ω) (𝓝[>] (0:ℝ))
      (𝓝 (conductivityCoeff χ w T DR D)):=by
  have H:=current_remainder_nonneg hχ hw hc T DR Ds
  have B(t:ℝ)(ht:0<t):|correction χ w T DR Ds c t|≤remainderSize χ w T DR Ds c/t^2:=
    true_current_remainder hχ hw hR hDs hc ht T
  have A:=(generic_freq_small (current_correction_measurable χ w T DR Ds c) H B).div_const T
  have Z:Tendsto (fun ω:ℝ=>conductivityCoeff χ w T DR D+
        remainderTransform (correction χ w T DR Ds c) ω/sqrt ω/T) (𝓝[>] 0)
        (𝓝 (conductivityCoeff χ w T DR D)):=by simpa using A.const_add (conductivityCoeff χ w T DR D)
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with ω (hω:0<ω)
  rw [(actual_current_subtracted hχ hw hT hR hD hDs hc hω).2]
  field_simp [hT.ne',sqrt_ne_zero'.mpr hω] <;>ring
#print axioms actual_current_subtracted
#print axioms actual_current_nonanalytic
end AdS5CFT4.Gauge.HydroTail.RCurrent
