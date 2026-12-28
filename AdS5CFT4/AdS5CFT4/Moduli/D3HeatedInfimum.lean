import AdS5CFT4.Moduli.D3HeatedCompetitors

/-! A two-sided first-order variational envelope, without an existence or
differentiability hypothesis on a hot minimizing surface. First take the
derivative with respect to nonnegative black-brane mass at a fixed cutoff. -/
noncomputable section
namespace AdS5CFT4.Moduli.HeatBall
open MeasureTheory Set Filter
open scoped Topology Interval

theorem trial_integral_upper {b ε M μ : ℝ} (hb : 0≤b) (hε : 0<ε) (hRM : S b ε≤M)
    (hμ : 0≤μ) (hsmall : μ*M^4≤1/2) :
    rayTrial μ b ε ≤ ballPrimitive (b/ε)+μ*(1+2*μ*M^4)*P1 b ε := by
  let Q := hemisphereProfile (b:=b) hε
  have hR := Spos b hε
  have e0 : (∫ r in (0:ℝ)..b, graphDensity r (Q.z r) (Q.dz r))=ballPrimitive (b/ε) := by
    rw [← cal_int hb Q]
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro r _
    exact (calibrated_hemisphere r _).symm
  have e1 : (∫ r in (0:ℝ)..b,r^4/(2*S b ε))=P1 b ε := by
    rw [intervalIntegral.integral_div,integral_pow]
    unfold P1
    norm_num
    ring
  have bk (r : ℝ) (hr : r∈Icc 0 b) : 0<1-μ*(Q.z r)^4 :=
    outside hμ (Q.pos r hr).le ((hemisphere_id hε hr).2.2.trans hRM) hsmall
  have hc := heat_cont Q.hcont Q.hdcont Q.pos bk
  have c0 := (profile_rect_cont Q).2
  have c1 : ContinuousOn (fun r : ℝ ↦ r^4/(2*S b ε)) (Icc 0 b) := by fun_prop
  rw [← uIcc_of_le hb] at hc c0 c1
  rw [← e0,← e1,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    c0.intervalIntegrable (c1.intervalIntegrable.const_mul _)]
  apply intervalIntegral.integral_mono_on hb hc.intervalIntegrable
    (c0.add (continuousOn_const.mul c1)).intervalIntegrable
  intro r hr
  let z := Q.z r
  have hz : 0<z := Q.pos r hr
  have hrz : S r z=S b ε := (hemisphere_id hε hr).1
  have hm : μ*z^4≤μ*M^4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.le ((hemisphere_id hε hr).2.2.trans hRM) _) hμ
  have b1 := heat_trial_bound r hz hμ (bk r hr)
  change heatDensity μ r z (-(r/z)) ≤ graphDensity r z (-(r/z)) + _
  rw [hrz] at b1
  apply b1.trans
  apply add_le_add_right
  have b2 := mul_le_mul_of_nonneg_left (reciprocal_upper (mul_nonneg hμ (pow_nonneg hz.le 4)) hm hsmall) hμ
  have h3 := mul_le_mul_of_nonneg_right b2 (div_nonneg (pow_nonneg hr.1 4)
    (by positivity : 0≤2*S b ε))
  change _ ≤ μ*(1+2*μ*M^4)*(r^4/(2*S b ε))
  convert h3 using 1 <;> ring

theorem inf_bounds {b ε δ M : ℝ} (hb : 0≤b) (hε : 0<ε) (hδ : 0<δ) (hδε : δ≤ε)
    (hRM : S b ε≤M) : ∃C : ℝ, 0≤C ∧ ∀ μ : ℝ, 0≤μ → μ*M^4≤1/2 →
    (ballPrimitive (b/ε)+μ*P1 b ε)/(1+C*μ^2) ≤ heatInf μ b ε δ M ∧
    heatInf μ b ε δ M ≤ ballPrimitive (b/ε)+μ*(1+2*μ*M^4)*P1 b ε := by
  obtain ⟨C,hC,herr⟩ := compact_error_bound b δ M hδ
  refine ⟨C,hC,fun μ hμ hs ↦ ?_⟩
  obtain ⟨P,hP⟩ := trial_competitor hb hε hδε hRM μ
  have hlow (Q : competitors μ b ε δ M) := heat_mean_lower hb hμ hC herr hs Q
  have hbd : BddBelow (Set.range (fun Q : competitors μ b ε δ M ↦ meanHeat μ Q.val)) := by
    refine ⟨(ballPrimitive (b/ε)+μ*P1 b ε)/(1+C*μ^2),?_⟩
    rintro _ ⟨Q,rfl⟩
    exact hlow Q
  unfold heatInf
  constructor
  · refine le_csInf (s:=Set.range (fun Q : competitors μ b ε δ M ↦ meanHeat μ Q.val)) ⟨meanHeat μ P.val,P,rfl⟩ ?_
    rintro _ ⟨Q,rfl⟩
    exact hlow Q
  · exact (csInf_le hbd ⟨P,rfl⟩).trans (hP.trans_le (trial_integral_upper hb hε hRM hμ hs))

/-- Right derivative of the *infimum* on the full nonradial graph class
in the indicated positive slab. There is no presumed hot extremal family. -/
theorem mass_derivative_inf {b ε δ M : ℝ} (hb : 0≤b) (hε : 0<ε) (hδ : 0<δ) (hδε : δ≤ε)
    (hRM : S b ε≤M) :
    Tendsto (fun μ : ℝ ↦ (heatInf μ b ε δ M - heatInf 0 b ε δ M)/μ)
      (𝓝[>] 0) (𝓝 (P1 b ε)) := by
  obtain ⟨C,hC,h⟩ := inf_bounds hb hε hδ hδε hRM
  obtain ⟨h0a,h0b⟩ := h 0 le_rfl (by norm_num)
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,div_one] at h0a h0b
  rw [le_antisymm h0b h0a]
  let a := ballPrimitive (b/ε)
  let d := P1 b ε
  have hl : Tendsto (fun μ : ℝ ↦ (d-C*μ*a)/(1+C*μ^2)) (𝓝[>] 0) (𝓝 d) := by
    have hc : ContinuousAt (fun μ : ℝ ↦ (d-C*μ*a)/(1+C*μ^2)) 0 := by fun_prop (disch:=norm_num)
    simpa using (hc.continuousWithinAt (s:=Ioi 0)).tendsto
  have hu : Tendsto (fun μ : ℝ ↦ (1+2*μ*M^4)*d) (𝓝[>] 0) (𝓝 d) := by
    have hc : ContinuousAt (fun μ : ℝ ↦ (1+2*μ*M^4)*d) 0 := by fun_prop
    simpa using (hc.continuousWithinAt (s:=Ioi 0)).tendsto
  have hM : 0<M := (Spos b hε).trans_le hRM
  have he : ∀ᶠ μ in 𝓝[>] (0:ℝ), μ*M^4≤1/2 :=
    ((eventually_lt_nhds (show 0 < 1/(2*M^4) by positivity)).filter_mono nhdsWithin_le_nhds).mono
      (fun μ hμ ↦ by apply le_of_lt; apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
                     exact (lt_div_iff₀ (by positivity)).mp hμ |> fun h ↦ by linarith only [h])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [self_mem_nhdsWithin,he] with μ hμ hs
    change 0<μ at hμ
    obtain ⟨lo,_⟩ := h μ hμ.le hs
    have den : 0<1+C*μ^2 := by positivity
    change (d-C*μ*a)/(1+C*μ^2) ≤ (heatInf μ b ε δ M-a)/μ
    apply (div_le_div_iff₀ den hμ).mpr
    change (a+μ*d)/(1+C*μ^2)≤_ at lo
    have e := (div_le_iff₀ den).mp lo
    linarith only [e]
  · filter_upwards [self_mem_nhdsWithin,he] with μ hμ hs
    change 0<μ at hμ
    obtain ⟨_,up⟩ := h μ hμ.le hs
    change (heatInf μ b ε δ M-a)/μ ≤ (1+2*μ*M^4)*d
    apply (div_le_iff₀ hμ).mpr
    change _≤a+μ*(1+2*μ*M^4)*d at up
    linarith only [up]

#print axioms mass_derivative_inf
end AdS5CFT4.Moduli.HeatBall
