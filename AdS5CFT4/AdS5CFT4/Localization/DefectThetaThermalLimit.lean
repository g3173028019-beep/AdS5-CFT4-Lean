import AdS5CFT4.Localization.DefectThetaThermalPhysical

/-! True fixed σ, growing arbitrary rank uniform-root thermal index:
the anomalous extensive multiplicative factor and its nonzero finite prefactor. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Filter
open scoped Topology

theorem power_succ_zero {z : ℂ} (h:‖z‖<1) :
    Tendsto (fun n : ℕ => z^(n+1)) atTop (𝓝 0) := by
  simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const z

theorem thermalLimit {σ : ℂ} (h : 0<σ.im) :
    Tendsto (fun n : ℕ => thermalPhysicalIndex σ n/(thermalA σ)^n) atTop
      (𝓝 ((poch (thermalQ σ) (thermalQ σ))^2/theta (thermalQ σ) (thermalA σ))) := by
  let q := thermalQ σ
  let a := thermalA σ
  have Q : ‖q‖<1 := qmag h
  have A : ‖a‖<1 := thermalA_norm_lt h
  have a0 : a≠0 := exp2_ne _
  have hqa : q=a^3 := thermal_cube σ
  have ht := thermal_strip a0 A hqa
  have hθ : theta q a≠0 := theta_open_strip_nonzero Q ht.1 A
  have hQ := power_succ_zero Q
  have hA := power_succ_zero A
  have hQA : Tendsto (fun n:ℕ=>q^(n+1)/a^(n+1)) atTop (𝓝 0) := by
    have H : q/a=a^2 := by rw [hqa]; field_simp [a0] <;> ring
    simpa only [← div_pow,H] using (power_succ_zero ht.2.2 :
      Tendsto (fun n:ℕ=>(a^2)^(n+1)) atTop (𝓝 0))
  have htheta := theta_limit hQ hA hQA
  have hpoch := poch_limit hQ hQ
  simp only [sub_zero,mul_one] at htheta hpoch
  have H := (htheta.div_const (theta q a)).mul
    (((tendsto_const_nhds (x:=poch q q)).div hpoch one_ne_zero).pow 2)
  have Hlim : (1/theta q a)*(poch q q/1)^2=(poch q q)^2/theta q a := by ring
  rw [Hlim] at H
  apply H.congr'
  filter_upwards [] with n
  rw [thermalPhysical_exact h]
  change theta (q^(n+1)) (a^(n+1))/theta q a * (poch q q/poch (q^(n+1)) (q^(n+1)))^2 =
    a^n*(theta (q^(n+1)) (a^(n+1))/theta q a)*(poch q q/poch (q^(n+1)) (q^(n+1)))^2/a^n
  rw [mul_comm (a^n),mul_assoc]
  field_simp [pow_ne_zero n a0] <;> ring

theorem thermalLimit_nonzero {σ : ℂ} (h : 0<σ.im) :
    (poch (thermalQ σ) (thermalQ σ))^2/theta (thermalQ σ) (thermalA σ)≠0 := by
  have Q : ‖thermalQ σ‖<1 := qmag h
  have A : ‖thermalA σ‖<1 := thermalA_norm_lt h
  have hθ := theta_open_strip_nonzero Q
    (thermal_strip (exp2_ne _) A (thermal_cube σ)).1 A
  exact div_ne_zero (pow_ne_zero _ (poch_q_nonzero Q)) hθ

#print axioms thermalLimit
#print axioms thermalLimit_nonzero
end AdS5CFT4.Localization.DefectIndexTheta
