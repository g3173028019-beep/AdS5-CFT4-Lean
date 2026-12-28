import AdS5CFT4.Gauge.StripTomographyReconstruct
/-! Positive smooth radial spatial metric with ordinary UV
behavior. For each finite turning depth a continuous radial
coefficient is bounded on its compact range, so both actual
Abel integrability conditions follow by comparison with the
true two-endpoint beta kernel. No global uniform H bound is
needed (or NEC assumption). -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Set Filter
open scoped Topology

theorem root6_mono {t s:ℝ}(ht:0≤t)(hs:t≤s):
    t^(1/6:ℝ)≤s^(1/6:ℝ):=rpow_le_rpow ht hs (by norm_num)

theorem g_bound_by_pair(H:ℝ→ℝ)(P:∀z,0≤H z){s B:ℝ}(sp:0<s)(bp:0≤B)
    (BH:∀z∈Icc 0 (s^(1/6:ℝ)),H z≤B){t:ℝ}(ht:t∈Ioo 0 s):
    g H t/sqrt (s-t)≤(B*s^(1/6:ℝ))*pairKernel 0 s t:=by
  have Z:t^(1/6:ℝ)∈Icc 0 (s^(1/6:ℝ)):=
    ⟨rpow_nonneg ht.1.le _,root6_mono ht.1.le ht.2.le⟩
  have E:t^(-(1/3:ℝ))=t^(1/6:ℝ)*(1/sqrt t):=by
    have C:1/sqrt t=t^(-(1/2:ℝ)):=by rw [rpow_neg ht.1.le,←sqrt_eq_rpow,one_div]
    rw [C,←rpow_add ht.1]
    norm_num
  unfold g pairKernel
  rw [E,sub_zero]
  have T:0≤1/sqrt t:=by positivity
  have A:0≤1/sqrt (s-t):=by positivity
  have V:t^(1/6:ℝ)*H (t^(1/6:ℝ))≤B*s^(1/6:ℝ):=by
    calc
      _≤t^(1/6:ℝ)*B:=mul_le_mul_of_nonneg_left (BH _ Z) (rpow_nonneg ht.1.le _)
      _≤s^(1/6:ℝ)*B:=mul_le_mul_of_nonneg_right Z.2 bp
      _=_:=by ring
  calc
    _=(t^(1/6:ℝ)*H (t^(1/6:ℝ)))*(1/sqrt (s-t)*(1/sqrt t)):=by ring
    _≤_:=mul_le_mul_of_nonneg_right V (mul_nonneg A T)

theorem bounded_abel_integrable(H:ℝ→ℝ)(M:Measurable H)(P:∀z,0≤H z){s B:ℝ}(sp:0<s)(bp:0≤B)
    (BH:∀z∈Icc 0 (s^(1/6:ℝ)),H z≤B):
    IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s):=by
  have F:Measurable (fun t=>g H t/sqrt (s-t)):=
    (g_measurable H M).div (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
  apply ((actual_pair_integrable sp).const_mul (B*s^(1/6:ℝ))).mono' F.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (g_nonnegative H P t ht.1) (sqrt_nonneg _))]
  exact g_bound_by_pair H P sp bp BH ht

theorem bounded_primitive_integrable(H:ℝ→ℝ)(M:Measurable H)(P:∀z,0≤H z){s B:ℝ}(sp:0<s)(bp:0≤B)
    (BH:∀z∈Icc 0 (s^(1/6:ℝ)),H z≤B):
    IntegrableOn (g H) (Ioo 0 s):=by
  apply ((actual_pair_integrable sp).const_mul (sqrt s*(B*s^(1/6:ℝ)))).mono' (g_measurable H M).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (g_nonnegative H P t ht.1)]
  have C:=g_bound_by_pair H P sp bp BH ht
  have T:0<sqrt (s-t):=sqrt_pos.mpr (sub_pos.mpr ht.2)
  have U:sqrt (s-t)≤sqrt s:=sqrt_le_sqrt (by linarith [ht.1])
  have Q:= (div_le_iff₀ T).mp C
  calc
    _≤(B*s^(1/6:ℝ))*pairKernel 0 s t*sqrt (s-t):=Q
    _≤(B*s^(1/6:ℝ))*pairKernel 0 s t*sqrt s:=
      mul_le_mul_of_nonneg_left U (by unfold pairKernel;positivity)
    _=_:=by ring

theorem compact_bounded_data(H:ℝ→ℝ)(C:Continuous H)(P:∀z,0≤H z)(s:ℝ):
    ∃B:ℝ,0≤B∧∀z∈Icc 0 (s^(1/6:ℝ)),H z≤B:=by
  obtain ⟨M,HM⟩:=isCompact_Icc.bddAbove_image (f:=H) (K:=Icc 0 (s^(1/6:ℝ))) C.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun z hz=>?_⟩
  exact (HM ⟨z,hz,rfl⟩).trans (le_max_left _ _)

theorem actual_metric_inverse(H:ℝ→ℝ)(C:Continuous H)(P:∀z,0≤H z){z:ℝ}(zp:0<z):
    H z=z^2/π*deriv (readback H) (z^6):=by
  apply actual_reconstructed_H H C P ?_ ?_ zp
  · intro s hs
    obtain ⟨B,bp,BH⟩:=compact_bounded_data H C P s
    exact bounded_abel_integrable H C.measurable P hs bp BH
  · intro s hs
    obtain ⟨B,bp,BH⟩:=compact_bounded_data H C P s
    exact bounded_primitive_integrable H C.measurable P hs bp BH

theorem actual_unique_geometry {H K:ℝ→ℝ}(HC:Continuous H)(HP:∀z,0≤H z)
    (KC:Continuous K)(KP:∀z,0≤K z)(same:∀z>0,length H z=length K z):
    ∀z>0,H z=K z:=by
  have D:data H=data K:=by
    funext s
    unfold data
    split_ifs with hs
    · rw [same _ (rpow_pos_of_pos hs _)]
    · rfl
  have E:readback H=readback K:=by funext s;unfold readback;rw [D]
  intro z zp
  rw [actual_metric_inverse H HC HP zp,actual_metric_inverse K KC KP zp,E]

#print axioms bounded_abel_integrable
#print axioms bounded_primitive_integrable
#print axioms actual_metric_inverse
#print axioms actual_unique_geometry
end AdS5CFT4.Gauge.StripTomography
