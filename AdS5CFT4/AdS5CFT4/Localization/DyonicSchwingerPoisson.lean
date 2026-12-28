import AdS5CFT4.Localization.DyonicSchwingerLattice
import AdS5CFT4.Localization.SphereU1FluxTheta
/-! Shifted Gaussian Poisson math reused from the independently
verified compact U(1) heat expression. The physical dyonic weight
uses only this common mathematical identity, not the YM gluing input. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.DyonicSchwinger
open SphereU1FluxTheta SphereU1HeatSpectrum

theorem shifted_poisson{a:ℝ}(A:0<a)(x:ℝ):
    (∑'m:ℤ,Complex.exp (-π*(a:ℂ)*((m:ℂ)+x)^2))=
      ((Real.sqrt a:ℂ)⁻¹)*∑'k:ℤ,
        Complex.exp (-π/(a:ℂ)*(k:ℂ)^2+2*π*Complex.I*x*(k:ℂ)):=by
  have F:factor a=Real.sqrt a:=by
    unfold factor
    rw [←sqrt_eq_rpow];simp only [one_div,Real.sqrt_inv,inv_inv]
  have H:=shifted_Poisson A x
  rw [F] at H
  have E: (∑'m:ℤ,Complex.exp (-π*(a:ℂ)*((m:ℂ)+x)^2))=(shiftedTheta a x:ℂ):=by
    unfold shiftedTheta
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have Q:(∑' k:ℤ,Complex.exp (-π/(a:ℂ)*(k:ℂ)^2+2*π*Complex.I*x*(k:ℂ)))=fluxTheta a x:=by
    unfold fluxTheta
    rw [←tsum_comp_neg]
    apply tsum_congr
    intro k
    push_cast
    congr 1
    ring
  rw [E,Q,H,←mul_assoc,inv_mul_cancel₀]
  · simp
  · exact_mod_cast (sqrt_pos.2 A).ne'
#print axioms shifted_poisson
end AdS5CFT4.Localization.DyonicSchwinger
