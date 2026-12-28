import AdS5CFT4.Localization.DefectThetaThermalNumerator
open Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectIndexTheta
theorem pathB_cont (σ:ℂ) : Continuous (fun t:ℝ=>genericB σ (boundaryTau σ t)) := by
  unfold genericB boundaryTau exp2
  fun_prop

theorem pathC_cont (σ:ℂ) : Continuous (fun t:ℝ=>genericC σ (boundaryTau σ t)) := by
  unfold genericC boundaryTau exp2
  fun_prop

theorem pathD_cont (σ:ℂ) : Continuous (fun t:ℝ=>genericD σ (boundaryTau σ t)) := by
  unfold genericD boundaryTau exp2
  fun_prop

theorem boundaryNumerator {σ : ℂ} (hσ:0<σ.im) (n:ℕ) :
    ContinuousAt (fun t:ℝ => thermalNumerator σ (boundaryTau σ t) n) 0 ∧
      thermalNumerator σ (boundaryTau σ 0) n≠0 := by
  let q := thermalQ σ
  let b := genericB σ (boundaryTau σ 0)
  let c := genericC σ (boundaryTau σ 0)
  let d := genericD σ (boundaryTau σ 0)
  have Q : ‖q‖<1 := qmag hσ
  have QN : ‖q^(n+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) Q (by omega)
  have hT : (boundaryTau σ 0).im = σ.im/2 := by rw [boundaryTau_im]; ring
  have hb := B_in_strip (by rw [hT]; linarith) (by rw [hT]; linarith)
  have hc := C_in_strip (by rw [hT]; linarith) (by rw [hT]; linarith)
  have hb0 : theta q b≠0 := theta_open_strip_nonzero Q hb.1 hb.2
  have hc0 : theta q c≠0 := theta_open_strip_nonzero Q hc.1 hc.2
  have hd0 : theta q d≠0 := boundaryD_nonzero_theta hσ
  have bnz : b≠0 := exp2_ne _
  have cnz : c≠0 := exp2_ne _
  have dnz : d≠0 := exp2_ne _
  have HB := ((theta_continuousAt QN (pow_ne_zero (n+1) bnz)).comp
      ((pathB_cont σ).continuousAt.pow (n+1))).div
      ((theta_continuousAt Q bnz).comp (pathB_cont σ).continuousAt) hb0
  have HC := ((theta_continuousAt QN (pow_ne_zero (n+1) cnz)).comp
      ((pathC_cont σ).continuousAt.pow (n+1))).div
      ((theta_continuousAt Q cnz).comp (pathC_cont σ).continuousAt) hc0
  have HD := (theta_continuousAt Q dnz).comp (pathD_cont σ).continuousAt
  constructor
  · exact (((HB.mul HC).mul HD).mul continuousAt_const)
  · unfold thermalNumerator
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero (theta_pow_nonzero Q hb.1 hb.2 (by omega)) hb0)
      (div_ne_zero (theta_pow_nonzero Q hc.1 hc.2 (by omega)) hc0)) hd0)
      (pow_ne_zero _ (div_ne_zero (poch_q_nonzero Q) (poch_q_nonzero QN)))

noncomputable def boundarySlope (σ : ℂ) (n:ℕ) : ℂ :=
  -(2*(Real.pi:ℂ)*Complex.I)*
        (poch (exp2 ((n+1:ℂ)*σ)) (exp2 ((n+1:ℂ)*σ)))^2*((n+1:ℂ)*2*σ/3)

theorem thermal_boundary_pole {σ:ℂ} (hσ:0<σ.im) (n:ℕ) (h3:3∣(n+1)) :
    Tendsto (fun t:ℝ => (t:ℂ)*genericPhysicalIndex σ (boundaryTau σ t) n)
      (𝓝[>]0) (𝓝 (thermalNumerator σ (boundaryTau σ 0) n/boundarySlope σ n)) := by
  let F := fun t:ℝ => theta ((thermalQ σ)^(n+1)) ((genericD σ (boundaryTau σ t))^(n+1))
  have hD : HasDerivAt F (boundarySlope σ n) 0 := by
    simpa [F,boundarySlope] using boundary_simple_zero (by omega : 0<n+1) h3 hσ
  have hD0 : F 0=0 := by
    unfold F
    rw [boundary_zero_mode h3]
    simp only [Complex.ofReal_zero,mul_zero]
    apply actual_zero
    simp [Complex.mul_im]
    exact mul_pos (by positivity) hσ
  have HD := hD.tendsto_slope_zero
  simp only [hD0,sub_zero,Complex.real_smul,Complex.ofReal_inv] at HD
  have HD' : Tendsto (fun t:ℝ=>(t:ℂ)⁻¹*F t) (𝓝[>]0) (𝓝 (boundarySlope σ n)) :=
    HD.mono_left (nhdsWithin_mono _ (by intro t ht; exact ne_of_gt ht))
  have hSlope0 : boundarySlope σ n≠0 := by
    simpa [boundarySlope] using boundary_derivative_ne_zero (by omega : 0<n+1) hσ
  have H := ((boundaryNumerator hσ n).1.tendsto.mono_left nhdsWithin_le_nhds).div HD' hSlope0
  apply H.congr'
  have htpos : ∀ᶠ t:ℝ in 𝓝[>]0, 0<t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t:ℝ in 𝓝[>]0, t<1/2 :=
    (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono (nhdsWithin_le_nhds)
  filter_upwards [htpos,htlt] with t ht hlt
  have hτ : 0<(boundaryTau σ t).im := by rw [boundaryTau_im]; positivity
  have hτ2 : 2*(boundaryTau σ t).im<σ.im := by
    rw [boundaryTau_im]
    nlinarith [mul_pos ht hσ]
  have Q := qmag hσ
  have hb := B_in_strip hτ (by linarith : (boundaryTau σ t).im<2*σ.im)
  have hc := C_in_strip hτ (by linarith : (boundaryTau σ t).im<2*σ.im)
  have hd := D_in_strip hτ hτ2
  rw [thermal_divide hσ n (theta_open_strip_nonzero Q hb.1 hb.2)
    (theta_open_strip_nonzero Q hc.1 hc.2) (theta_open_strip_nonzero Q hd.1 hd.2)]
  have ht0 : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hf0 : F t≠0 := theta_pow_nonzero Q hd.1 hd.2 (by omega)
  change thermalNumerator σ (boundaryTau σ t) n / ((t:ℂ)⁻¹*F t) =
    (t:ℂ)*(thermalNumerator σ (boundaryTau σ t) n/F t)
  field_simp [ht0,hf0] <;> ring

theorem thermal_boundary_residue_nonzero {σ:ℂ} (hσ:0<σ.im) (n:ℕ) :
    thermalNumerator σ (boundaryTau σ 0) n/boundarySlope σ n≠0 := by
  exact div_ne_zero (boundaryNumerator hσ n).2
    (by simpa [boundarySlope] using boundary_derivative_ne_zero (by omega : 0<n+1) hσ)

#print axioms thermal_boundary_pole
#print axioms thermal_boundary_residue_nonzero
end AdS5CFT4.Localization.DefectIndexTheta
