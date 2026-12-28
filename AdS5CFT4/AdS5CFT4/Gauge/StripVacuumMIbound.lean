import AdS5CFT4.Gauge.StripVacuumEWCS
/-! Quantitative consistency inequality between the actual
connected cross-section candidate and candidate mutual information.
The strip width integral C≤1 by a genuine elementary comparison
and integrable endpoint. Therefore E_W≥I/2 for all positive equal
strip widths and gaps in the selected two-candidate regime. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set MeasureTheory Filter
open scoped Interval Topology
def auxSlope(t:ℝ):ℝ:=t/sqrt (1-t^2)
theorem aux_positive {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0<auxSlope t:=by
  unfold auxSlope
  have G:t^2<1:=by simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide:2≠0)
  exact div_pos h.1 (sqrt_pos.mpr (sub_pos.mpr G))
theorem slope_le_aux {t:ℝ}(h:t∈Ioo (0:ℝ) 1):slope t≤auxSlope t:=by
  have A:t^2≤1:=by simpa using pow_le_pow_left₀ h.1.le h.2.le 2
  have B:t^3≤t:=by rw [pow_succ,mul_comm];exact mul_le_of_le_one_right h.1.le A
  have C:t^6≤t^2:=by
    have E:t^4≤1:=by simpa using pow_le_pow_left₀ h.1.le h.2.le 4
    nlinarith [mul_le_mul_of_nonneg_left E (sq_nonneg t)]
  have G:t^2<1:=by simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide:2≠0)
  unfold slope auxSlope
  calc _≤t/sqrt (1-t^6):=div_le_div_of_nonneg_right B (sqrt_nonneg _)
       _≤_:=div_le_div_of_nonneg_left h.1.le (sqrt_pos.mpr (sub_pos.mpr G)) (sqrt_le_sqrt (sub_le_sub_left C _))
theorem aux_interval:IntervalIntegrable auxSlope volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),integrableOn_Ioc_iff_integrableOn_Ioo]
  have A:IntervalIntegrable (fun t:ℝ=>t^(-(1/2):ℝ)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have B:IntervalIntegrable (fun t:ℝ=>(1-t)^(-(1/2):ℝ)) volume 0 1:=by simpa using (A.comp_sub_left 1).symm
  have C:IntegrableOn (fun t:ℝ=>(1-t)^(-(1/2):ℝ)) (Ioo 0 1):=B.1.mono_set Ioo_subset_Ioc_self
  have M:Measurable auxSlope:=by unfold auxSlope;fun_prop
  apply C.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  have H:t^2≤t:=by
    have A:=mul_le_of_le_one_right ht.1.le ht.2.le
    simpa [pow_two] using A
  rw [Real.norm_of_nonneg (aux_positive ht).le,Real.rpow_neg (sub_nonneg.mpr ht.2.le),←Real.sqrt_eq_rpow]
  unfold auxSlope
  calc _≤1/sqrt (1-t^2):=div_le_div_of_nonneg_right ht.2.le (sqrt_nonneg _)
       _≤(sqrt (1-t))⁻¹:=by rw [←one_div];exact one_div_le_one_div_of_le (sqrt_pos.mpr (sub_pos.mpr ht.2)) (sqrt_le_sqrt (sub_le_sub_left H _))
theorem aux_integral:(∫t in (0:ℝ)..1,auxSlope t)=1:=by
  let F:=fun t:ℝ=> -sqrt (1-t^2)
  have C:Continuous F:=by unfold F;fun_prop
  have D(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt F (auxSlope t) t:=by
    have G:t^2<1:=by simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide:2≠0)
    unfold F auxSlope
    apply ((((hasDerivAt_pow 2 t).const_sub 1).sqrt (sub_pos.mpr G).ne').neg).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) C.continuousOn D aux_interval]
  norm_num [F]
theorem width_at_most_one:widthConst≤1:=by
  rw [←aux_integral]
  unfold widthConst
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) slope_interval aux_interval (fun t ht=>slope_le_aux ht)
theorem connected_information_bound {L G ℓ d:ℝ}
    (lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d)(con:d<(sqrt 3-1)*ℓ):
    mutualCandidate L G ℓ d/2<connectedEW L G ℓ d:=by
  have A:0<gapFactor ℓ d:=(gap_sign wp dp).mpr con
  have K:0<entropyCoeff L G:=coeff_pos lp gp
  rw [candidate_exact lp gp wp dp,max_eq_right (mul_nonneg K.le A.le),connected_cross_area lp gp wp dp]
  unfold entropyCoeff
  have B:0< L^3*widthConst^2/(2*G):=by positivity [width_positive]
  have E:widthConst*gapFactor ℓ d < 1/d^2-1/(2*ℓ+d)^2:=by
    have S:1/(2*ℓ+d)^2<1/ℓ^2:=one_div_lt_one_div_of_lt (by positivity) ((sq_lt_sq₀ wp.le (by positivity)).mpr (by linarith))
    calc _≤gapFactor ℓ d:=mul_le_of_le_one_left A.le width_at_most_one
         _<_:=by unfold gapFactor;rw [show 2/ℓ^2=2*(1/ℓ^2) by ring];linarith only [S]
  have J:=mul_lt_mul_of_pos_left E B
  convert J using 1 <;>field_simp [gp.ne',wp.ne',dp.ne',(show 0<2*ℓ+d by positivity).ne'] <;>ring
theorem selected_information_bound {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    mutualCandidate L G ℓ d/2≤selectedEW L G ℓ d:=by
  by_cases H:d<(sqrt 3-1)*ℓ
  · rw [selectedEW,if_pos H];exact (connected_information_bound lp gp wp dp H).le
  · rw [selectedEW,if_neg H,(zero_mutual lp gp wp dp).mpr (le_of_not_gt H)]
    norm_num
#print axioms width_at_most_one
#print axioms connected_information_bound
#print axioms selected_information_bound
end AdS5CFT4.Gauge.StripVacuum
