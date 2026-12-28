import AdS5CFT4.Gauge.HydroTailFubini
import AdS5CFT4.Gauge.HydroTailFrequencyRemainder
/-! True full selected Gaussian fluctuation EFT subtracted Kubo
response, including mixed and oscillating sound terms. Long-time
model alone does not fix the microscopic viscosity; the subtracted
infrared nonanalytic coefficient is well defined. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def nonoscTime(T D Ds ω t:ℝ):ℝ:=
   (cos (ω*t)-1)*tailCoeff T D Ds/(t*sqrt t)
theorem nonosc_time_integral {D Ds ω:ℝ}(hD:0<D)(hDs:0<Ds)(hω:0<ω)(T:ℝ):
    IntegrableOn (nonoscTime T D Ds ω) (Ioi 0)∧
    (∫t in Ioi (0:ℝ),nonoscTime T D Ds ω t)=T^2/(2*π^2)*
       ((7/15:ℝ)*subtracted (2*D) ω+(1/15:ℝ)*subtracted (2*Ds) ω):=by
  obtain ⟨I1,V1⟩:=actual_time_equals_momentum (a:=2*D) (by positivity) hω
  obtain ⟨I2,V2⟩:=actual_time_equals_momentum (a:=2*Ds) (by positivity) hω
  have E:nonoscTime T D Ds ω=fun t:ℝ=>T^2/(2*π^2)*
      ((7/15:ℝ)*((cos (ω*t)-1)*timeWeight (2*D) t)+
       (1/15:ℝ)*((cos (ω*t)-1)*timeWeight (2*Ds) t)):=by
    funext t;unfold nonoscTime tailCoeff timeWeight;ring
  rw [E]
  constructor
  · exact ((I1.const_mul _).add (I2.const_mul _)).const_mul _
  · rw [integral_const_mul,integral_add (I1.const_mul _) (I2.const_mul _),
      integral_const_mul,integral_const_mul,V1,V2]

def fullExcess(T D c ω:ℝ):ℝ:=1/T*
   (∫t in Ioi (0:ℝ),(cos (ω*t)-1)*leadingCorr T D (2*D/3) c t)
theorem actual_full_excess {T D c ω:ℝ}(hT:0<T)(hD:0<D)(hc:0<c)(hω:0<ω):
    IntegrableOn (fun t:ℝ=>(cos (ω*t)-1)*leadingCorr T D (2*D/3) c t) (Ioi 0)∧
    fullExcess T D c ω=transportExcess T D ω+oscResponse T D (2*D/3) c ω/T:=by
  have Ds:0<2*D/3:=by positivity
  obtain ⟨I1,V1⟩:=nonosc_time_integral hD Ds hω T
  obtain ⟨I2,V2⟩:=actual_freq_remainder_bound hD Ds hc hω T
  have E(t:ℝ)(ht:0<t):(cos (ω*t)-1)*leadingCorr T D (2*D/3) c t=
      nonoscTime T D (2*D/3) ω t+(cos (ω*t)-1)*correction T D (2*D/3) c t:=by
    rw [actual_corr_split hD Ds ht]
    unfold nonoscTime;ring
  constructor
  · apply (I1.add I2).congr_fun _ measurableSet_Ioi
    intro t ht;exact (E t ht).symm
  · unfold fullExcess
    rw [setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun t ht=>E t ht),integral_add I1 I2,V1]
    unfold transportExcess oscResponse
    rw [show 2*(2*D/3)=4*D/3 by ring]
    field_simp [hT.ne'] <;>ring

/-- The actual finite-rank infrared thermal loop generates a
sqrt(ω) variation of Re η. Oscillatory terms are independently
o(sqrt ω). A local analytic τ_π coefficient cannot account for
this correction. This is a selected EFT statement, not the full
microscopic finite-N correlator. -/
theorem full_nonanalytic_limit {T D c:ℝ}(hT:0<T)(hD:0<D)(hc:0<c):
    Tendsto (fun ω=>fullExcess T D c ω/sqrt ω) (𝓝[>] (0:ℝ))
      (𝓝 (-T*(7+soundRatio)/(240*π*D*sqrt D))) :=by
  have A:=(actual_osc_negligible hD (by positivity:0<2*D/3) hc T).div_const T
  have E:Tendsto (fun ω:ℝ=> -T*(7+soundRatio)/(240*π*D*sqrt D)+
       (oscResponse T D (2*D/3) c ω/sqrt ω)/T) (𝓝[>] 0)
       (𝓝 (-T*(7+soundRatio)/(240*π*D*sqrt D))) :=by simpa using A.const_add (-T*(7+soundRatio)/(240*π*D*sqrt D))
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with ω (hω:0<ω)
  rw [(actual_full_excess hT hD hc hω).2,actual_nonanalytic hD hω T]
  field_simp [sqrt_ne_zero'.mpr hω,hT.ne',pi_ne_zero,hD.ne',sqrt_ne_zero'.mpr hD] <;>ring
#print axioms actual_full_excess
#print axioms full_nonanalytic_limit
end AdS5CFT4.Gauge.HydroTail
