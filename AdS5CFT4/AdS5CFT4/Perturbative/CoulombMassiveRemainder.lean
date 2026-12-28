import AdS5CFT4.Perturbative.CoulombMassiveQuadratic

/-! # Uniform controlled low-energy expansion of the actual massive box

The error of the literal rational denominator after order two is an
exact rational identity, uniformly bounded by a positive subthreshold
margin on the entire cube. Integrate it against the actual simplex
measure, preserving a strict cubic remainder rather than using a
formal expansion of a loop integral.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set MeasureTheory Filter
open scoped Topology

def err (r : ℝ) := r^3*(4+3*r)/(1-r)^2

theorem rational_remainder {z : ℝ} (hz : 1-z≠0) :
    1/(1-z)^2-(1+2*z+3*z^2)=z^3*(4-3*z)/(1-z)^2 := by
  field_simp
  ring

theorem normalized_remainder {z r : ℝ} (hr : 0≤r) (hr' : r<1) (hz : |z|≤r) :
    |1/(1-z)^2-(1+2*z+3*z^2)|≤err r := by
  have H : 0<1-z := by linarith [le_trans (le_abs_self z) hz]
  have D : 0<1-r := sub_pos.mpr hr'
  rw [rational_remainder H.ne',err,abs_div,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg (1-z))]
  have A : |z|^3 ≤ r^3 := pow_le_pow_left₀ (abs_nonneg _) hz _
  have B : |4-3*z|≤4+3*r := by
    calc
      _ ≤ |(4:ℝ)|+|3*z| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  have C : (1-r)^2≤(1-z)^2 := by
    have Z : 1-r≤1-z := by linarith [le_trans (le_abs_self z) hz]
    nlinarith [sq_nonneg ((1-z)-(1-r)),mul_nonneg D.le (sub_nonneg.mpr Z)]
  calc
    _ ≤ r^3*(4+3*r)/(1-z)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul A B (abs_nonneg _) (by positivity)) (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos D) C

theorem actual_remainder_point {M s t : ℝ} (hM : 0<M) (hρ : rho M s t<1)
    {z : Cube} (hz : z∈boxRegion) :
    |boxDensity M s t z-approxDensity M s t z| ≤
      (err (rho M s t)/M^2)*weight z := by
  let v:=delta s t z/M
  have V : |v|≤rho M s t := delta_bound hM hz
  have H : 0<1-v := by linarith [le_trans (le_abs_self v) V]
  have W : 0≤weight z := weight_nonneg hz
  have D : den M s t z=M*(1-v) := by unfold den v;field_simp <;>ring
  rw [approx_eq hM,boxDensity,D]
  change |weight z/(M*(1-v))^2-weight z/M^2*(1+2*v+3*v^2)|≤_
  rw [show weight z/(M*(1-v))^2-weight z/M^2*(1+2*v+3*v^2)=
      weight z/M^2*(1/(1-v)^2-(1+2*v+3*v^2)) by field_simp <;>ring,
    abs_mul,abs_of_nonneg (by positivity : 0≤weight z/M^2)]
  calc
    _ ≤ weight z/M^2*err (rho M s t) :=
      mul_le_mul_of_nonneg_left (normalized_remainder (rho_nonneg hM) hρ V) (by positivity)
    _ = _ := by ring

theorem controlled_box {M s t : ℝ} (hM : 0<M) (hρ : rho M s t<1) :
    |boxIntegral M s t-approx M s t|≤err (rho M s t)/(6*M^2) := by
  rw [boxIntegral,←approx_integral,←integral_sub (box_L1 hM hρ) (approx_L1 M s t)]
  apply abs_integral_le_integral_abs.trans
  have H := integral_mono_ae ((box_L1 hM hρ).sub (approx_L1 M s t)).abs
    (weight_L1.const_mul (err (rho M s t)/M^2))
    (region_ae.mono (fun _ hz=>actual_remainder_point hM hρ hz))
  rw [integral_const_mul,weight_mass] at H
  exact H.trans_eq (by ring)

#print axioms rational_remainder
#print axioms controlled_box
end AdS5CFT4.Perturbative.CoulombMassive
