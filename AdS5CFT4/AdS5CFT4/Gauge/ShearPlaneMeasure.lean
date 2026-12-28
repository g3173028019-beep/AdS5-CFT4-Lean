import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Exact transverse-plane rational integrals for the stress shear

This is two-dimensional **transverse integration inside the four-dimensional
boundary**, not a compactification or the three-dimensional CFT normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearPlane
open Real MeasureTheory Set Filter
open scoped Topology

def radial (A : ℝ) (n : ℕ) (r : ℝ) := r/(A+r^2)^(n+1)
private def primitive (A : ℝ) (n : ℕ) (r : ℝ) := (-1/(2*(n:ℝ)))/(A+r^2)^n

private theorem rd {A : ℝ} (hA : 0<A) {n : ℕ} (hn : 0<n) (r : ℝ) :
    HasDerivAt (primitive A n) (radial A n r) r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := ((hasDerivAt_const r A).fun_add (hasDerivAt_pow 2 r)).fun_pow (m+1)
  have D := (hasDerivAt_const r (-1/(2*((m+1:ℕ):ℝ)))).fun_div h
    (show (A+r^2)^(m+1) ≠ 0 by positivity)
  apply D.congr_deriv
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Nat.reduceSub,pow_one,zero_add,zero_mul,
    zero_sub,neg_mul,neg_div,neg_neg,radial]
  rw [pow_succ (A+r^2) (m+1),pow_succ (A+r^2) m]
  field_simp [show A+r^2 ≠ 0 by positivity]; ring

private theorem ptop {A : ℝ} {n : ℕ} (hn : 0<n) : Tendsto (primitive A n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn.ne').comp
    (tendsto_atTop_add_const_left atTop A (tendsto_pow_atTop (by decide : 2≠0))))

theorem radial_integrable {A : ℝ} (hA : 0<A) {n : ℕ} (hn : 0<n) :
    IntegrableOn (radial A n) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (fun r _ => rd hA hn r) _ (ptop hn)
  intro r hr; unfold radial; positivity [hr.out]

theorem radial_mass {A : ℝ} (hA : 0<A) {n : ℕ} (hn : 0<n) :
    (∫ r in Ioi 0, radial A n r) = 1/(2*(n:ℝ)*A^n) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => rd hA hn r) (radial_integrable hA hn) (ptop hn)]
  simp [primitive]; ring

theorem angular_fourth_zero : (∫ θ in Ioo (-π) π, cos (4*θ)) = 0 := by
  rw [setIntegral_congr_set (f:=fun θ : ℝ => cos (4*θ)) Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have D (θ : ℝ) : HasDerivAt (fun u : ℝ => sin (4*u)/4) (cos (4*θ)) θ := by
    convert (((hasDerivAt_id θ).const_mul 4).sin.div_const 4) using 1 <;> simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => D θ) ((show Continuous (fun θ : ℝ => cos (4*θ)) by fun_prop).intervalIntegrable _ _)]
  have h := sin_nat_mul_pi 4
  norm_num at h; rw [show 4*(-π)=-(4*π) by ring, sin_neg,h]; ring

/-- Exact Cartesian area integral of a radial inverse power, including
the polar Jacobian and the full angular volume. -/
theorem plane_mass {A : ℝ} (hA : 0<A) {n : ℕ} (hn : 0<n) :
    (∫ p : ℝ × ℝ, 1/(A+(p.1^2+p.2^2))^(n+1)) = π/((n:ℝ)*A^n) := by
  rw [←integral_comp_polarCoord_symm,polarCoord_target]
  have area (p : ℝ×ℝ) :
      p.1 • (1/(A+((polarCoord.symm p).1^2+(polarCoord.symm p).2^2))^(n+1)) =
      radial A n p.1 * (fun _ : ℝ => (1:ℝ)) p.2 := by
    simp only [polarCoord_symm_apply,smul_eq_mul,mul_pow]
    rw [←mul_add,Real.cos_sq_add_sin_sq]; simp [radial,div_eq_mul_inv]
  simp_rw [area]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (μ:=volume) (ν:=volume) (radial A n) (fun _ : ℝ => (1:ℝ)),radial_mass hA hn,integral_const]
  simp only [MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  ring

#print axioms radial_mass
#print axioms plane_mass
end AdS5CFT4.Gauge.ShearPlane
