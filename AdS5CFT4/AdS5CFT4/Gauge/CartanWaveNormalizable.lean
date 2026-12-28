import AdS5CFT4.Gauge.CartanWaveSlope
/-! Actual normalizable (r⁻²) coefficients, not merely vanishing UV
values, of the two regular EF static potentials. The original Lorentzian
one-forms are smooth in the ingoing chart across the finite positive
horizon; no Euclidean horizon-gauge condition is inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanWave
open Filter Set Complex
open scoped Topology

theorem av0_scaled {H:ℝ} (μ:ℝ) :
    Tendsto (fun r=>r^2*av0 μ H r) atTop (𝓝 (-μ*H^2)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold av0 RCurrent.potential
  field_simp [hr.ne'] <;>ring

theorem one_log_jet:HasDerivAt (fun t:ℝ=>Real.log (1+t)) 1 0:=by
  have D:HasDerivAt (fun t:ℝ=>1+t) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add 1
  have E:= (Real.hasDerivAt_log (show (1+(0:ℝ))≠0 by norm_num)).comp 0 D
  simpa [Function.comp_def] using E

theorem az0_scaled {H:ℝ} (hh:0<H) (L B μ:ℝ):
    Tendsto (fun r=>r^2*az0 L H B μ r) atTop (𝓝 (L^4*B*μ/2)):=by
  have L0:Tendsto (fun t:ℝ=>Real.log (1+t)/t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [div_eq_mul_inv,mul_comm] using one_log_jet.tendsto_slope_zero_right
  have U:Tendsto (fun r:ℝ=>(H/r)^2) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_id).pow 2
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact pow_pos (div_pos hh hr) 2
  have T:=(L0.comp U).const_mul (L^4*B*μ/2)
  simp only [mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold az0
  change L^4*B*μ/2*(Real.log (1+(H/r)^2)/(H/r)^2)=_
  field_simp [hr.ne',hh.ne'] <;>ring

theorem finite_EF_horizon {H:ℝ} (hh:0<H) (L B μ:ℝ):
    DifferentiableAt ℝ (av0 μ H) H ∧ DifferentiableAt ℝ (az0 L H B μ) H:=
  ⟨(av0_d μ H hh).differentiableAt,(az0_d L H B μ hh hh).differentiableAt⟩
/-- Pull (A_v,A_r=0,A_0) back to the actual EF Fourier chart.
The three original exterior derivatives give F_rv,F_r0,F_v0.
No independent electric profile is assumed for the UV constraint. -/
def avMode (s k:ℂ) (b:ℝ→ℂ) (v r z:ℝ):ℂ:=amp s k v z*b r
def azMode (s k:ℂ) (a:ℝ→ℂ) (v r z:ℝ):ℂ:=amp s k v z*a r
def electricMode (s k:ℂ) (b a:ℝ→ℂ) (r:ℝ):ℂ:=s*a r-I*k*b r

theorem original_wave_field (s k b' a':ℂ) (b a:ℝ→ℂ) (r:ℝ)
    (Db:HasDerivAt b b' r) (Da:HasDerivAt a a' r):
    deriv (fun t=>avMode s k b 0 t 0) r=b' ∧
    deriv (fun t=>azMode s k a 0 t 0) r=a' ∧
    deriv (fun v=>azMode s k a v r 0) 0-
      deriv (fun z=>avMode s k b 0 r z) 0=electricMode s k b a r:=by
  refine ⟨?_,?_,?_⟩
  · simpa [avMode,amp] using Db.deriv
  · simpa [azMode,amp] using Da.deriv
  · unfold azMode avMode electricMode
    rw [((amp_v s k).mul_const (a r)).deriv,((amp_z s k).mul_const (b r)).deriv]

theorem source_free_electric (s k:ℂ) (b a:ℝ→ℂ)
    (hb:Tendsto b atTop (𝓝 0)) (ha:Tendsto a atTop (𝓝 0)):
    Tendsto (electricMode s k b a) atTop (𝓝 0):=by
  have T:=(ha.const_mul s).sub (hb.const_mul (I*k))
  unfold electricMode;simpa using T

#print axioms original_wave_field
#print axioms source_free_electric
#print axioms av0_scaled
#print axioms az0_scaled
#print axioms finite_EF_horizon
end AdS5CFT4.Gauge.CartanWave
