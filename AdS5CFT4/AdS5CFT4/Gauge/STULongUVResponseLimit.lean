import AdS5CFT4.Gauge.STULongUVSourceLimit
/-! Genuine finite parts of both BF scalar profiles and all
three dual axions after their actual physical source logs are
removed. The original weighted value equations determine
the derivative exactly, including sourced solutions. These
are bare finite data in the fixed logarithmic scale t=1/r,
not a choice-independent renormalized Brown–York stress. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
open AdS5CFT4.Gauge.UVLimit
def uvFiniteResponse(y:ℝ→State15)(src:UVSources)(t:ℝ):UVResponses:=
  uvResponseRead (y t)-(Real.log t) • uvSourceTail src
theorem actual_uv_response_derivative{Q:Charge}{h t:ℝ}(hp:0<h)(tp:0<t)(hr:h<1/t)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(y:ℝ→State15)(src:UVSources)
    (J:HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    HasDerivAt (uvFiniteResponse y src) ((t⁻¹:ℝ) • (uvSourceTail (uvSourceRead (y t)-src))) t:=by
  let L:=uvResponseC.restrictScalars ℝ
  have D:=L.hasFDerivAt.comp_hasDerivAt t J
  have H:HasDerivAt (fun t=>uvResponseRead (y t)) ((t⁻¹:ℝ) • uvSourceTail (uvSourceRead (y t))) t:=by
    apply D.congr_deriv
    rw [map_smul]
    congr 1
    change uvResponseRead (uvRankOperator Q h s (k:ℂ) t (y t))=_
    rw [actual_uv_operator_ext hp tp hr qp temp hs hk]
    exact uv_response_actual_derivative _ _ _ _ _ _ _
  have G:=((Real.hasDerivAt_log tp.ne').smul_const (uvSourceTail src))
  apply (H.sub G).congr_deriv
  rw [←smul_sub]
  congr 1
theorem actual_uv_finite_response_limits{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {δ0:ℝ}(dp:0<δ0)(y:ℝ→State15)
    (J:∀t∈Ioo 0 δ0,HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    ∃src:UVSources,∃resp:UVResponses,
      Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src)∧
      Tendsto (uvFiniteResponse y src) (𝓝[>] (0:ℝ)) (𝓝 resp)∧
      ∃C δ:ℝ,0≤C∧0<δ∧δ≤δ0∧∀t∈Ioo 0 δ,
        ‖uvSourceRead (y t)-src‖≤C*sqrt t∧‖uvFiniteResponse y src t-resp‖≤2*C*sqrt t:=by
  obtain ⟨src,S,C,ρ,C0,ρp,ρ0,SB⟩:=actual_uv_source_limits hp hs hk dp y J
  let δ:=min ρ (1/h)
  have δp:0<δ:=lt_min ρp (one_div_pos.mpr hp)
  let D:=fun t=>(t⁻¹:ℝ) • uvSourceTail (uvSourceRead (y t)-src)
  have H(t:ℝ)(ht:t∈Ioo 0 δ):t∈Ioo 0 ρ:=⟨ht.1,ht.2.trans_le (min_le_left ..)⟩
  have δ0':δ≤δ0:=(min_le_left ..).trans ρ0
  have E:∀t∈Ioo 0 δ,HasDerivAt (uvFiniteResponse y src) (D t) t:=by
    intro t ht
    have hi:h<1/t:=(lt_one_div hp ht.1).mpr (ht.2.trans_le (min_le_right ..))
    exact actual_uv_response_derivative hp ht.1 hi qp temp hs hk y src
      (J t ⟨ht.1,ht.2.trans_le δ0'⟩)
  have DB:∀t∈Ioo 0 δ,‖D t‖≤C/sqrt t:=by
    intro t ht
    unfold D
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    calc
      _ ≤ t⁻¹*‖uvSourceRead (y t)-src‖:=mul_le_mul_of_nonneg_left (source_tail_norm _) (inv_pos.mpr ht.1).le
      _ ≤ t⁻¹*(C*sqrt t):=mul_le_mul_of_nonneg_left (SB t (H t ht)) (inv_pos.mpr ht.1).le
      _ = _:=by field_simp [ht.1.ne',(sqrt_pos.mpr ht.1).ne'];rw [sq_sqrt ht.1.le];ring
  obtain ⟨resp,R,RB⟩:=derivative_endpoint δp C0 E DB
  exact ⟨src,resp,S,R,C,δ,C0,δp,δ0',fun t ht=>⟨SB t (H t ht),RB t ht⟩⟩
#print axioms actual_uv_response_derivative
#print axioms actual_uv_finite_response_limits
end AdS5CFT4.Gauge.STULongDual
