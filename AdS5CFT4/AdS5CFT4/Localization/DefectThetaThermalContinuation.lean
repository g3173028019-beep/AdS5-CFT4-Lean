import AdS5CFT4.Localization.DefectThetaThermalStrips

/-! Analytically continued uniform thermal holonomy readout in the second
strip. One true quasi-period shift changes the extensive rate. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Filter
open scoped Topology

theorem generic_shifted_exact {q b c d w : ℂ} {n : ℕ}
    (Q : ‖q‖<1) (q0:q≠0) (d0:d≠0) (hw : IsPrimitiveRoot w (n+1))
    (hb : theta q b≠0) (hc : theta q c≠0)
    (hd : theta q (q*d)≠0) :
    genericThermalIndex q b c d w n * d^n =
      genericThermalIndex q b c (q*d) w n := by
  have hd0 : theta q d≠0 := by rw [quasi Q q0 d0]; exact mul_ne_zero (neg_ne_zero.mpr d0) hd
  have hQ : ‖q^(n+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Q (by omega)
  have H : theta (q^(n+1)) (d^(n+1))/theta q d =
      d^n*(theta (q^(n+1)) ((q*d)^(n+1))/theta q (q*d)) := by
    rw [quasi hQ (pow_ne_zero _ q0) (pow_ne_zero _ d0),← mul_pow,quasi Q q0 d0]
    field_simp [hd,d0]
    ring
  rw [genericThermal_exact Q hw hb hc hd0,genericThermal_exact Q hw hb hc hd,H]
  have hp := pow_ne_zero n d0
  by_cases hz : theta (q^(n+1)) ((q*d)^(n+1))=0
  · simp [hz]
  · field_simp [hp,hz,hd] <;>ring

theorem generic_root_inside_limit {q b c d : ℂ} (Q : ‖q‖<1)
    (hb : ‖q‖<‖b‖ ∧ ‖b‖<1) (hc : ‖q‖<‖c‖ ∧ ‖c‖<1)
    (hd : ‖q‖<‖d‖ ∧ ‖d‖<1) :
    Tendsto (fun n : ℕ => genericThermalIndex q b c d (thermalW n) n) atTop
      (𝓝 (theta q d*(poch q q)^2/(theta q b*theta q c))) := by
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
  exact (genericThermal_exact Q (thermal_primitive n) hb0 hc0 hd0).symm

theorem generic_outside_limit {σ τ : ℂ} (hσ:0<σ.im)
    (h : σ.im<2*τ.im) (hh : τ.im<2*σ.im) :
    Tendsto (fun n : ℕ => genericPhysicalIndex σ τ n*(genericD σ τ)^n) atTop
      (𝓝 (theta (thermalQ σ) (thermalQ σ*genericD σ τ)*
        (poch (thermalQ σ) (thermalQ σ))^2/
        (theta (thermalQ σ) (genericB σ τ)*theta (thermalQ σ) (genericC σ τ)))) := by
  let q := thermalQ σ
  let b := genericB σ τ
  let c := genericC σ τ
  let d := genericD σ τ
  have Q : ‖q‖<1 := qmag hσ
  have hb := B_in_strip (by linarith : 0<τ.im) hh
  have hc := C_in_strip (by linarith : 0<τ.im) hh
  have hd := D_shift_in_strip h hh
  have H := generic_root_inside_limit Q hb hc hd
  apply H.congr'
  filter_upwards [] with n
  rw [genericPhysical_binding]
  exact (generic_shifted_exact Q (exp2_ne _) (exp2_ne _) (thermal_primitive n)
    (theta_open_strip_nonzero Q hb.1 hb.2) (theta_open_strip_nonzero Q hc.1 hc.2)
    (theta_open_strip_nonzero Q hd.1 hd.2)).symm

theorem D_outside_norm {σ τ : ℂ} (h : σ.im<2*τ.im) : 1<‖genericD σ τ‖ := by
  unfold genericD
  rw [exp2_norm,Real.one_lt_exp_iff]
  norm_num [Complex.div_im,Complex.add_im,Complex.sub_im,Complex.mul_im]
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]

theorem generic_outside_limit_ne_zero {σ τ : ℂ} (hσ:0<σ.im)
    (h : σ.im<2*τ.im) (hh : τ.im<2*σ.im) :
    theta (thermalQ σ) (thermalQ σ*genericD σ τ)*
        (poch (thermalQ σ) (thermalQ σ))^2/
        (theta (thermalQ σ) (genericB σ τ)*theta (thermalQ σ) (genericC σ τ))≠0 := by
  have Q := qmag hσ
  have hb := B_in_strip (by linarith : 0<τ.im) hh
  have hc := C_in_strip (by linarith : 0<τ.im) hh
  have hd := D_shift_in_strip h hh
  exact div_ne_zero (mul_ne_zero (theta_open_strip_nonzero Q hd.1 hd.2)
    (pow_ne_zero _ (poch_q_nonzero Q)))
    (mul_ne_zero (theta_open_strip_nonzero Q hb.1 hb.2) (theta_open_strip_nonzero Q hc.1 hc.2))

#print axioms generic_outside_limit
#print axioms generic_outside_limit_ne_zero
end AdS5CFT4.Localization.DefectIndexTheta
