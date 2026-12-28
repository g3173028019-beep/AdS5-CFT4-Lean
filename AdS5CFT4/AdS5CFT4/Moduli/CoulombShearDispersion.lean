import AdS5CFT4.Moduli.CoulombShearInverseMoment
/-! Genuine four-subtracted Euclidean shear response at q=Q²≥0.
The order q⁴ coefficient is its convergent inverse spectral moment.
No divergent un-subtracted stress correlator is invoked. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open Real MeasureTheory Set Filter
open scoped Topology

def fourSubtracted(m q s:ℝ):ℝ:=
 stressThreshold m s*((s+q)⁻¹-s⁻¹+q/s^2-q^2/s^3+q^3/s^4)
def shearDispersion(m q s:ℝ):ℝ:=shearInverse m s*(s/(s+q))

theorem actual_four_factor {m q:ℝ}(mp:0<m)(hq:0≤q)(s:ℝ):
 fourSubtracted m q s=q^4*shearDispersion m q s:=by
 unfold fourSubtracted shearDispersion shearInverse
 by_cases H:4*m^2<s
 · have S:0<s:=by nlinarith
   have T:0<s+q:=add_pos_of_pos_of_nonneg S hq
   field_simp [S.ne',T.ne']
   ring
 · rw [stress_below (le_of_not_gt H)]
   simp

theorem shear_inverse_nonneg(m s:ℝ):0≤shearInverse m s:=by
 unfold shearInverse
 by_cases H:4*m^2<s
 · have S:0<s:=by nlinarith [sq_nonneg m]
   rw [actual_stress_above H]
   positivity
 · rw [stress_below (le_of_not_gt H),zero_div]

theorem shear_dispersion_bound {m q:ℝ}(mp:0<m)(hq:0≤q)(s:ℝ):
 ‖shearDispersion m q s‖≤shearInverse m s:=by
 unfold shearDispersion
 by_cases H:4*m^2<s
 · have S:0<s:=by nlinarith
   have T:0<s+q:=add_pos_of_pos_of_nonneg S hq
   rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (shear_inverse_nonneg _ _) (div_nonneg S.le T.le))]
   exact mul_le_of_le_one_right (shear_inverse_nonneg _ _) ((div_le_one T).mpr (by linarith))
 · simp [shearInverse,stress_below (le_of_not_gt H)]

theorem shear_dispersion_integrable {m q:ℝ}(mp:0<m)(hq:0≤q):
 Integrable (shearDispersion m q):=by
 have I:Integrable (shearInverse m):=(actual_shear_inverse_moment mp).1
 have M:Measurable (fun s:ℝ=>s/(s+q)):=by fun_prop
 exact I.mono' (I.aestronglyMeasurable.mul M.aestronglyMeasurable)
  (.of_forall (shear_dispersion_bound mp hq))

theorem actual_shear_dispersion_limit {m:ℝ}(mp:0<m):
 Tendsto (fun q:ℝ=>∫s:ℝ,shearDispersion m q s) (𝓝[>]0) (𝓝 (shearFourth m)):=by
 obtain ⟨I,E⟩:=actual_shear_inverse_moment mp
 have J:=tendsto_integral_filter_of_dominated_convergence
  (μ:=volume) (l:=𝓝[>] (0:ℝ)) (F:=fun q=>shearDispersion m q)
  (f:=shearInverse m) (shearInverse m)
  (.of_forall fun q=>I.aestronglyMeasurable.mul
    ((by fun_prop : Measurable (fun s:ℝ=>s/(s+q))).aestronglyMeasurable))
  ?_ I ?_
 · rwa [E] at J
 · filter_upwards [self_mem_nhdsWithin] with q hq
   exact .of_forall (shear_dispersion_bound mp (show 0<q from hq).le)
 · filter_upwards [] with s
   by_cases H:4*m^2<s
   · have S:0<s:=by nlinarith
     have U:s+(0:ℝ)≠0:=by rw [add_zero];exact S.ne'
     have Q:ContinuousAt (fun q:ℝ=>s/(s+q)) 0:=
       continuousAt_const.div (continuousAt_const.add continuousAt_id) U
     have L: Tendsto (fun q:ℝ=>s/(s+q)) (𝓝[>]0) (𝓝 1):=by
       simpa [S.ne'] using Q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
     simpa [shearDispersion] using L.const_mul (shearInverse m s)
   · simp [shearDispersion,shearInverse,stress_below (le_of_not_gt H),tendsto_const_nhds]

theorem actual_four_subtracted_coefficient{m:ℝ}(mp:0<m):
 Tendsto (fun q:ℝ=>(∫s:ℝ,fourSubtracted m q s)/q^4) (𝓝[>]0) (𝓝 (shearFourth m)):=by
 apply (actual_shear_dispersion_limit mp).congr'
 filter_upwards [self_mem_nhdsWithin] with q hq
 have qp:0<q:=hq
 simp_rw [actual_four_factor mp qp.le]
 rw [integral_const_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ qp.ne')]

#print axioms actual_four_factor
#print axioms actual_four_subtracted_coefficient
end AdS5CFT4.Moduli.CoulombShear
