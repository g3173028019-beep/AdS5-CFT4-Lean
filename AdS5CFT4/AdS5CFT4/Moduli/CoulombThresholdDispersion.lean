import AdS5CFT4.Moduli.CoulombThresholdInverseMoment
/-! The actual twice-subtracted Euclidean spectral response at
q=Q²≥0. Its q² coefficient is the independently measured inverse
spectral moment. Uniform pointwise bounds control the limiting
integral; no un-subtracted divergent correlator is invoked. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set MeasureTheory
open scoped Topology
def dispersionKernel(m q s:ℝ):ℝ:=inverseSpectralIntegrand m s*(s/(s+q))
def doubleSubtracted(m q s:ℝ):ℝ:=threshold m s*((s+q)⁻¹-s⁻¹+q/s^2)
theorem actual_dispersion_factor{m q:ℝ}(mp:0<m)(hq:0≤q)(s:ℝ):
 doubleSubtracted m q s=q^2*dispersionKernel m q s:=by
 unfold doubleSubtracted dispersionKernel inverseSpectralIntegrand threshold
 by_cases H:4*m^2<s
 · have sp:0<s:=(show 0≤4*m^2 by positivity).trans_lt H
   have sq:0<s+q:=add_pos_of_pos_of_nonneg sp hq
   simp only [if_pos H]
   field_simp [sp.ne',sq.ne',pi_ne_zero]
   ring
 · simp [H]
def spectralSecond(m:ℝ):ℝ:=1/(960*π^2*m^4)
theorem actual_dispersion_bounds{m q:ℝ}(mp:0<m)(hq:0≤q)(s:ℝ):
 0≤dispersionKernel m q s ∧ dispersionKernel m q s ≤ inverseSpectralIntegrand m s ∧
  (4*m^2/(4*m^2+q))*inverseSpectralIntegrand m s≤dispersionKernel m q s:=by
 by_cases H:4*m^2<s
 · have a:0<4*m^2:=by positivity
   have sp:0<s:=a.trans H
   have sq:0<s+q:=add_pos_of_pos_of_nonneg sp hq
   have aq:0<4*m^2+q:=add_pos_of_pos_of_nonneg a hq
   have I:0 ≤ inverseSpectralIntegrand m s:=by
    unfold inverseSpectralIntegrand threshold
    rw [if_pos H]
    positivity
   have F:0≤s/(s+q):=div_nonneg sp.le sq.le
   have G:s/(s+q)≤1:=(div_le_one₀ sq).mpr (by linarith)
   have J:4*m^2/(4*m^2+q)≤s/(s+q):=by
    apply (div_le_div_iff₀ aq sq).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) hq]
   unfold dispersionKernel
   exact ⟨mul_nonneg I F,by simpa using mul_le_mul_of_nonneg_left G I,
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left J I⟩
 · unfold dispersionKernel inverseSpectralIntegrand threshold
   simp [H]
theorem dispersion_integrable{m q:ℝ}(mp:0<m)(hq:0≤q):Integrable (dispersionKernel m q):=by
 have I:Integrable (inverseSpectralIntegrand m):=(actual_inverse_spectral_moment mp).1
 have A:Measurable (fun s:ℝ=>s/(s+q)):=by fun_prop
 apply I.mono' (I.aestronglyMeasurable.mul A.aestronglyMeasurable)
 filter_upwards with s
 obtain ⟨P,Q,_⟩:=actual_dispersion_bounds mp hq s
 change ‖dispersionKernel m q s‖ ≤ inverseSpectralIntegrand m s
 rw [Real.norm_eq_abs,abs_of_nonneg P]
 exact Q
theorem actual_dispersion_integral_bound{m q:ℝ}(mp:0<m)(hq:0≤q):
 (4*m^2/(4*m^2+q))*spectralSecond m≤(∫s:ℝ,dispersionKernel m q s) ∧
 (∫s:ℝ,dispersionKernel m q s)≤spectralSecond m:=by
 obtain ⟨I,E⟩:=actual_inverse_spectral_moment mp
 have J:=dispersion_integrable mp hq
 have A:=integral_mono (I.const_mul (4*m^2/(4*m^2+q))) J (fun s=>(actual_dispersion_bounds mp hq s).2.2)
 have B:=integral_mono J I (fun s=>(actual_dispersion_bounds mp hq s).2.1)
 rw [integral_const_mul,E] at A
 rw [E] at B
 exact ⟨A,B⟩
theorem actual_dispersion_limit{m:ℝ}(mp:0<m):
 Tendsto (fun q:ℝ=>∫s:ℝ,dispersionKernel m q s) (𝓝[>]0) (𝓝 (spectralSecond m)):=by
 have a:0<4*m^2:=by positivity
 have C:ContinuousAt (fun q:ℝ=>(4*m^2/(4*m^2+q))*spectralSecond m) 0:=by
  apply ContinuousAt.mul _ continuousAt_const
  exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (show 4*m^2+0≠0 by rw [add_zero];exact a.ne')
 have Lo:Tendsto (fun q:ℝ=>(4*m^2/(4*m^2+q))*spectralSecond m) (𝓝[>]0) (𝓝 (spectralSecond m)):=by
  simpa [a.ne'] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Lo tendsto_const_nhds
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   exact (actual_dispersion_integral_bound mp (show 0<q from hq).le).1
 · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
   exact (actual_dispersion_integral_bound mp (show 0<q from hq).le).2
theorem actual_double_subtracted_coefficient{m:ℝ}(mp:0<m):
 Tendsto (fun q:ℝ=>(∫s:ℝ,doubleSubtracted m q s)/q^2) (𝓝[>]0) (𝓝 (spectralSecond m)):=by
 apply (actual_dispersion_limit mp).congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
 have qp:0<q:=hq
 simp_rw [actual_dispersion_factor mp qp.le]
 rw [integral_const_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ qp.ne')]
#print axioms actual_dispersion_factor
#print axioms actual_double_subtracted_coefficient
end AdS5CFT4.Moduli.CoulombThreshold
