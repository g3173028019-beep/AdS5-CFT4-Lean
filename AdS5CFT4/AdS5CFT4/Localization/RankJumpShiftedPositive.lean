import AdS5CFT4.Localization.RankJumpShiftedWeights
import AdS5CFT4.Localization.BoundaryFlavorSinhc
/-! Odd Nahm charge has a removable zero of the original imaginary
shifted cosh at a=0, canceled by the central root of the numerator.
Use the already proved genuine regular sinhc factor, retaining
positive weights for both parity classes. -/
noncomputable section
open Real Filter Set Finset MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpShifted
open BoundaryFlavor

theorem odd_regular_factor(a:ℝ):regularOdd a=(2*π*sinhc (π*a))⁻¹:=by
  by_cases A:a=0
  · simp [A,regularOdd,sinhc,one_div]
  · have P:π*a≠0:=mul_ne_zero pi_ne_zero A
    have S:sinh (π*a)≠0:=sinh_ne_zero.mpr P
    rw [regularOdd,if_neg A,sinhc,if_neg P]
    field_simp [A,pi_ne_zero,S]

theorem odd_regular_pos(a:ℝ):0<regularOdd a:=by
  rw [odd_regular_factor]
  have :=sinhc_pos (π*a)
  positivity
theorem odd_regular_bound(a:ℝ):regularOdd a≤1:=by
  rw [odd_regular_factor]
  apply inv_le_one_of_one_le₀
  calc
    _≤2*π:=by linarith [pi_gt_three]
    _≤_:=by
      have H:=sinhc_ge (π*a)
      nlinarith [mul_nonneg (show 0≤2*π by positivity) (sub_nonneg.mpr H)]

theorem odd_regular_cont_at_zero:Tendsto regularOdd (𝓝 (0:ℝ)) (𝓝 (1/(2*π))) :=by
  have A:Tendsto (fun a:ℝ=>π*a) (𝓝 0) (𝓝 0):=by
    have H:Tendsto (fun a:ℝ=>a) (𝓝 0) (𝓝 0):=tendsto_id
    simpa using H.const_mul π
  have B:Tendsto (fun a:ℝ=>2*π*sinhc (π*a)) (𝓝 0) (𝓝 (2*π)):=by
    simpa [Function.comp_apply] using (sinhc_at_zero.comp A).const_mul (2*π)
  have C:=B.inv₀ (by positivity : (2*π:ℝ)≠0)
  rw [←one_div] at C
  exact C.congr' (Eventually.of_forall (fun a=>(odd_regular_factor a).symm))
theorem odd_regular_measurable:Measurable regularOdd:=by
  rw [show regularOdd=(fun a:ℝ=>(2*π*sinhc (π*a))⁻¹) from funext odd_regular_factor]
  exact (measurable_const.mul (sinhc_meas.comp (measurable_const.mul measurable_id))).inv

theorem even_poly_pos(m:ℕ)(a:ℝ):0<evenPoly m a:=by
  unfold evenPoly
  exact Finset.prod_pos (fun i _=>by positivity)
theorem odd_poly_pos(m:ℕ)(a:ℝ):0<oddPoly m a:=by
  unfold oddPoly
  exact Finset.prod_pos (fun i _=>by positivity)
theorem even_weight_pos(m:ℕ)(a:ℝ):0<evenWeight m a:=by
  unfold evenWeight
  exact div_pos (even_poly_pos m a) (by positivity)
theorem odd_weight_pos(m:ℕ)(a:ℝ):0<oddWeight m a:=
  mul_pos (odd_poly_pos m a) (odd_regular_pos a)

theorem even_weight_bound(m:ℕ)(a:ℝ):evenWeight m a≤evenPoly m a:=by
  unfold evenWeight
  have B:1≤2*cosh (π*a):=by linarith [one_le_cosh (π*a)]
  exact div_le_self (even_poly_pos m a).le B
theorem odd_weight_bound(m:ℕ)(a:ℝ):oddWeight m a≤oddPoly m a:=
  (mul_le_mul_of_nonneg_left (odd_regular_bound a) (odd_poly_pos m a).le).trans_eq (mul_one _)

theorem even_weight_meas(m:ℕ):Measurable (evenWeight m):=by
  unfold evenWeight evenPoly
  fun_prop
theorem odd_weight_meas(m:ℕ):Measurable (oddWeight m):=by
  unfold oddWeight
  exact (show Measurable (oddPoly m) by unfold oddPoly;fun_prop).mul odd_regular_measurable

#print axioms odd_regular_cont_at_zero
#print axioms even_weight_pos
#print axioms odd_weight_pos
end AdS5CFT4.Localization.RankJumpShifted
