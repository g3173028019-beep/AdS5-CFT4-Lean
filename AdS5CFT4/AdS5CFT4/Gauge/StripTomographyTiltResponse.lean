import AdS5CFT4.Gauge.StripTomographyTiltBranch
import AdS5CFT4.Gauge.StripTomographyRegular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! The infinitesimal time-separation is an actual derivative of
the improper integral of the spacelike HRT profile, not a formal
expansion under its moving square-root singularity. Here the
turning depth is fixed and the selected path has E-dependent
spatial momentum P(E). -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Filter Set
open scoped Topology

def timeSep(H F:ℝ→ℝ)(Z e:ℝ):ℝ:=2*(∫z in Ioo 0 Z,e*tiltKernel H F Z e z)

theorem tilt_kernel_meas {H F:ℝ→ℝ}(HC:Measurable H)(FC:Measurable F)(Z e:ℝ):
    Measurable (tiltKernel H F Z e):=by
  unfold tiltKernel turnD turnD0
  fun_prop

theorem tilt_kernel0_positive {H F:ℝ→ℝ}{Z z:ℝ}(hp:0≤H z)(fp:0<F z)
    (hz:z∈Ioo 0 Z):0≤tiltKernel H F Z 0 z:=by
  unfold tiltKernel
  exact div_nonneg (mul_nonneg hp (pow_nonneg hz.1.le _)) (mul_nonneg fp.le (sqrt_nonneg _))

theorem tilt_kernel0_integrable {H F:ℝ→ℝ}{Z B:ℝ}(Zp:0<Z)(Bp:0≤B)
    (HM:Measurable H)(FM:Measurable F)
    (HP:∀z∈Ioo 0 Z,0≤H z)(FP:∀z∈Ioo 0 Z,0<F z)
    (bounded:∀z∈Ioo 0 Z,H z/F z≤B):
    IntegrableOn (tiltKernel H F Z 0) (Ioo 0 Z):=by
  apply ((actual_pair_integrable Zp).const_mul (B*Z^4)).mono'
    ((tilt_kernel_meas HM FM Z 0).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (tilt_kernel0_positive (HP _ hz) (FP _ hz) hz)]
  have D0:=turn_d0_positive hz Zp
  have S:0<sqrt (turnD0 Z z):=sqrt_pos.mpr D0
  have S1:0<sqrt (Z-z):=sqrt_pos.mpr (sub_pos.mpr hz.2)
  have S2:0<sqrt z:=sqrt_pos.mpr hz.1
  have SZ:0<sqrt Z:=sqrt_pos.mpr Zp
  have T:sqrt (Z-z)/sqrt Z≤sqrt (turnD0 Z z):=by
    rw [←sqrt_div (sub_nonneg.mpr hz.2.le)]
    exact sqrt_le_sqrt (turn_d0_lower hz.1.le hz.2.le Zp)
  have I:1/sqrt (turnD0 Z z)≤sqrt Z/sqrt (Z-z):=by
    have E:=one_div_le_one_div_of_le (div_pos S1 SZ) T
    simpa [one_div_div] using E
  have A:sqrt z≤sqrt Z:=sqrt_le_sqrt hz.2.le
  have A1:sqrt Z≤Z/sqrt z:=by
    apply (le_div_iff₀ S2).mpr
    calc
      _≤sqrt Z*sqrt Z:=mul_le_mul_of_nonneg_left A SZ.le
      _=Z:=mul_self_sqrt Zp.le
  have W:0≤H z/F z:=div_nonneg (HP _ hz) (FP _ hz).le
  have ez:turnD F Z 0 z=turnD0 Z z:=by simp [turnD]
  unfold tiltKernel pairKernel
  rw [ez,sub_zero]
  calc
    _=(H z/F z)*z^3*(1/sqrt (turnD0 Z z)):=by ring
    _≤B*Z^3*(1/sqrt (turnD0 Z z)):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (bounded _ hz) (pow_le_pow_left₀ hz.1.le hz.2.le _) (pow_nonneg hz.1.le _) Bp
    _≤B*Z^3*(sqrt Z/sqrt (Z-z)):=mul_le_mul_of_nonneg_left I (by positivity)
    _≤B*Z^3*((Z/sqrt z)/sqrt (Z-z)):=mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right A1 S1.le) (by positivity)
    _=B*Z^4*(1/sqrt (Z-z)*(1/sqrt z)):=by ring

theorem tilt_kernel_continuous0 {H F:ℝ→ℝ}{Z z:ℝ}(Zp:0<Z)(hz:z∈Ioo 0 Z)
    (fp:0<F z):ContinuousAt (fun e=>tiltKernel H F Z e z) 0:=by
  have D:Continuous (fun e=>turnD F Z e z):=by unfold turnD;fun_prop
  have E:(F z*sqrt (turnD F Z 0 z))≠0:=mul_ne_zero fp.ne'
    ((sqrt_pos.mpr (by simpa [turnD] using turn_d0_positive hz Zp)).ne')
  exact continuousAt_const.div
    (continuousAt_const.mul (continuous_sqrt.continuousAt.comp D.continuousAt)) E

theorem tilt_integral_limit {H F:ℝ→ℝ}{Z M B:ℝ}(Zp:0<Z)(Mp:0≤M)(Bp:0≤B)
    (HM:Measurable H)(FM:Measurable F)
    (HP:∀z∈Ioo 0 Z,0≤H z)(FP:∀z∈Ioo 0 Z,0<F z)
    (bounded:∀z∈Ioo 0 Z,H z/F z≤B)
    (recip:∀z∈Ioo 0 Z,|1/F z-1/F Z|≤M*(Z-z)):
    Tendsto (fun e=>∫z in Ioo 0 Z,tiltKernel H F Z e z) (𝓝 0)
      (𝓝 (∫z in Ioo 0 Z,tiltKernel H F Z 0 z)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) Z)
  have Meas:∀ᶠ e:ℝ in 𝓝 0,AEStronglyMeasurable (tiltKernel H F Z e) μ:=
    Eventually.of_forall (fun e=>(tilt_kernel_meas HM FM Z e).aestronglyMeasurable)
  have C:Continuous (fun e:ℝ=>e^2*Z^7*M):=by fun_prop
  have small:∀ᶠ e:ℝ in 𝓝 0,e^2*Z^7*M<(1/2:ℝ):=
    C.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have Bound:∀ᶠ e:ℝ in 𝓝 0,∀ᵐz ∂μ,‖tiltKernel H F Z e z‖≤sqrt 2*tiltKernel H F Z 0 z:=by
    filter_upwards [small] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have E:=tilt_kernel_bound Zp hz (HP _ hz) (FP _ hz) Mp (recip _ hz) he.le
    rw [Real.norm_eq_abs,abs_of_nonneg E.1]
    exact E.2
  have I:= (tilt_kernel0_integrable Zp Bp HM FM HP FP bounded).const_mul (sqrt 2)
  have P:∀ᵐz ∂μ,Tendsto (fun e=>tiltKernel H F Z e z) (𝓝 0) (𝓝 (tiltKernel H F Z 0 z)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (tilt_kernel_continuous0 Zp hz (FP _ hz)).tendsto
  exact tendsto_integral_filter_of_dominated_convergence _ Meas Bound I P

theorem actual_tilt_derivative {H F:ℝ→ℝ}{Z M B:ℝ}(Zp:0<Z)(Mp:0≤M)(Bp:0≤B)
    (HM:Measurable H)(FM:Measurable F)
    (HP:∀z∈Ioo 0 Z,0≤H z)(FP:∀z∈Ioo 0 Z,0<F z)
    (bounded:∀z∈Ioo 0 Z,H z/F z≤B)
    (recip:∀z∈Ioo 0 Z,|1/F z-1/F Z|≤M*(Z-z)):
    HasDerivAt (timeSep H F Z) (2*(∫z in Ioo 0 Z,tiltKernel H F Z 0 z)) 0:=by
  have L:=(tilt_integral_limit Zp Mp Bp HM FM HP FP bounded recip).const_mul 2
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (L.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have en:e≠0:=he
  simp only [timeSep,zero_mul,integral_zero,mul_zero,sub_zero,zero_add,smul_eq_mul,integral_const_mul]
  field_simp [en] <;> ring

theorem actual_tilt_width_relation(H F:ℝ→ℝ){Z:ℝ}(Zp:0<Z):
    2*(∫z in Ioo 0 Z,tiltKernel H F Z 0 z)=Z^3*length (fun z=>H z/F z) Z:=by
  have E:(∫z in Ioo 0 Z,tiltKernel H F Z 0 z)=
      Z^3*(∫z in Ioo 0 Z,profileSlope (fun z=>H z/F z) Z z):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have P:0<Z^6-z^6:=sub_pos.mpr (pow_lt_pow_left₀ hz.2 hz.1.le (by norm_num))
    have D:turnD F Z 0 z=(Z^6-z^6)/Z^6:=by
      unfold turnD turnD0
      simp [sub_div,Zp.ne']
    unfold tiltKernel profileSlope
    rw [D,sqrt_div P.le,show sqrt (Z^6)=Z^3 by rw [show Z^6=(Z^3)^2 by ring,sqrt_sq (by positivity)]]
    by_cases E:F z=0
    · simp [E]
    · field_simp [E,Zp.ne',(sqrt_pos.mpr P).ne'] <;> ring
  unfold length
  rw [E]
  ring

#print axioms tilt_kernel0_integrable
#print axioms tilt_integral_limit
#print axioms actual_tilt_derivative
#print axioms actual_tilt_width_relation
end AdS5CFT4.Gauge.StripTomography
