import AdS5CFT4.Localization.DefectThetaThermalGeneral
import AdS5CFT4.Localization.DefectThetaThermalLimit

/-! True two-sided magnitude strip of the prescribed uniform thermal
holonomy product. The allowed physical domain is the first strip only;
the second is an analytic continuation of the original expression. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Filter
open scoped Topology

theorem theta_scaled_one {q z : ℂ} (Q : ‖q‖<1) (h1 : ‖q‖<‖z‖) (h2 : ‖z‖<1) :
    Tendsto (fun n : ℕ => theta (q^(n+1)) (z^(n+1))) atTop (𝓝 1) := by
  have hdiv : ‖q/z‖<1 := by
    rw [norm_div]
    exact (div_lt_one ((norm_nonneg q).trans_lt h1)).mpr h1
  have H := theta_limit (power_succ_zero Q) (power_succ_zero h2)
    (by simpa only [div_pow] using power_succ_zero hdiv)
  simpa using H

theorem lower_strip {σ u : ℂ} (h : 0<u.im) (hh : u.im<σ.im) :
    ‖thermalQ σ‖<‖exp2 u‖ ∧ ‖exp2 u‖<1 := by
  unfold thermalQ
  rw [exp2_norm,exp2_norm,Real.exp_lt_one_iff,Real.exp_lt_exp]
  constructor <;> nlinarith [mul_pos Real.pi_pos h,mul_pos Real.pi_pos (sub_pos.mpr hh)]

theorem B_in_strip {σ τ : ℂ} (h : 0<τ.im) (hh : τ.im<2*σ.im) :
    ‖thermalQ σ‖<‖genericB σ τ‖ ∧ ‖genericB σ τ‖<1 := by
  unfold genericB
  apply lower_strip <;> (norm_num [Complex.div_im,Complex.add_im,Complex.sub_im,Complex.mul_im]; linarith)

theorem C_in_strip {σ τ : ℂ} (h : 0<τ.im) (hh : τ.im<2*σ.im) :
    ‖thermalQ σ‖<‖genericC σ τ‖ ∧ ‖genericC σ τ‖<1 := by
  unfold genericC
  apply lower_strip <;> (norm_num [Complex.div_im,Complex.add_im,Complex.mul_im]; linarith)

theorem D_in_strip {σ τ : ℂ} (h : 0<τ.im) (hh : 2*τ.im<σ.im) :
    ‖thermalQ σ‖<‖genericD σ τ‖ ∧ ‖genericD σ τ‖<1 := by
  unfold genericD
  apply lower_strip <;> (norm_num [Complex.div_im,Complex.add_im,Complex.sub_im,Complex.mul_im]; linarith)

theorem D_shift_in_strip {σ τ : ℂ} (h : σ.im<2*τ.im) (hh : τ.im<2*σ.im) :
    ‖thermalQ σ‖<‖thermalQ σ*genericD σ τ‖ ∧ ‖thermalQ σ*genericD σ τ‖<1 := by
  unfold thermalQ genericD
  rw [← exp2_add]
  apply lower_strip <;> (norm_num [Complex.div_im,Complex.add_im,Complex.sub_im,Complex.mul_im]; linarith)

theorem generic_inside_limit {σ τ : ℂ} (h : 0<τ.im) (hh : 2*τ.im<σ.im) :
    Tendsto (genericPhysicalIndex σ τ) atTop
      (𝓝 (theta (thermalQ σ) (genericD σ τ) *
        (poch (thermalQ σ) (thermalQ σ))^2 /
        (theta (thermalQ σ) (genericB σ τ)*theta (thermalQ σ) (genericC σ τ)))) := by
  let q := thermalQ σ
  let b := genericB σ τ
  let c := genericC σ τ
  let d := genericD σ τ
  have hs : 0<σ.im := by linarith
  have Q : ‖q‖<1 := qmag hs
  have hb := B_in_strip h (by linarith : τ.im<2*σ.im)
  have hc := C_in_strip h (by linarith : τ.im<2*σ.im)
  have hd := D_in_strip h hh
  have hb0 := theta_open_strip_nonzero Q hb.1 hb.2
  have hc0 := theta_open_strip_nonzero Q hc.1 hc.2
  have hd0 := theta_open_strip_nonzero Q hd.1 hd.2
  have B := (theta_scaled_one Q hb.1 hb.2).div_const (theta q b)
  have C := (theta_scaled_one Q hc.1 hc.2).div_const (theta q c)
  have D := (theta_scaled_one Q hd.1 hd.2).div_const (theta q d)
  have P := poch_limit (power_succ_zero Q) (power_succ_zero Q)
  simp only [sub_zero] at P
  have H := ((B.mul C).div D (div_ne_zero one_ne_zero hd0)).mul
    (((tendsto_const_nhds (x:=poch q q)).div P one_ne_zero).pow 2)
  have he : ((1/theta q b)*(1/theta q c))/(1/theta q d)*(poch q q/1)^2 =
      theta q d*(poch q q)^2/(theta q b*theta q c) := by field_simp [hb0,hc0,hd0]
  rw [he] at H
  apply H.congr'
  filter_upwards [] with n
  exact (genericPhysical_exact hs n hb0 hc0 hd0).symm

theorem generic_inside_limit_ne_zero {σ τ : ℂ} (h : 0<τ.im) (hh : 2*τ.im<σ.im) :
    theta (thermalQ σ) (genericD σ τ) *
        (poch (thermalQ σ) (thermalQ σ))^2 /
        (theta (thermalQ σ) (genericB σ τ)*theta (thermalQ σ) (genericC σ τ))≠0 := by
  have Q := qmag (by linarith : 0<σ.im)
  have hb := B_in_strip h (by linarith : τ.im<2*σ.im)
  have hc := C_in_strip h (by linarith : τ.im<2*σ.im)
  have hd := D_in_strip h hh
  exact div_ne_zero (mul_ne_zero (theta_open_strip_nonzero Q hd.1 hd.2)
    (pow_ne_zero _ (poch_q_nonzero Q)))
    (mul_ne_zero (theta_open_strip_nonzero Q hb.1 hb.2) (theta_open_strip_nonzero Q hc.1 hc.2))

#print axioms generic_inside_limit
#print axioms generic_inside_limit_ne_zero
end AdS5CFT4.Localization.DefectIndexTheta
