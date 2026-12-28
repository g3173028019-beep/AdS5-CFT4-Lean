import AdS5CFT4.Localization.DyonicSchwingerMellin
/-! The evaluated triple Schwinger weight is literally the source
three-exponent automorphic summand in its positive-square convention.
For positive integer u₃ this is the same even signed power of π(np−mq)
in Eq.3.7. No analytic continuation is asserted. -/
noncomputable section
open Real UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice

theorem source_power(ρ:SL(2,ℤ))(z:ℍ)(u:Triple)(v:Lattice)(H:pairing (charge ρ) v≠0):
    powerMode ρ z u v=cost z (charge ρ)^(u.1+u.2.2)*(cost z v)^(-u.2.1)*
      ((π*(pairing (charge ρ) v:ℝ))^2)^(-u.2.2):=by
  have C:=cost_strict z _ (charge_nonzero ρ)
  have D:0<π^2*(pairing (charge ρ) v:ℝ)^2:=by
    have P:(pairing (charge ρ) v:ℝ)≠0:=by exact_mod_cast H
    positivity
  have E:(1/cost z (charge ρ))^(-u.1)=cost z (charge ρ)^u.1:=by
    rw [one_div,Real.inv_rpow C.le,Real.rpow_neg C.le,inv_inv]
  have Z:(π^2*(pairing (charge ρ) v:ℝ)^2/cost z (charge ρ))^(-u.2.2)=
      (π^2*(pairing (charge ρ) v:ℝ)^2)^(-u.2.2)*cost z (charge ρ)^u.2.2:=by
    rw [Real.div_rpow D.le C.le,Real.rpow_neg C.le,div_inv_eq_mul]
  unfold powerMode a1 a2 a3
  rw [if_neg H,E,Z,Real.rpow_add C, mul_pow]
  ring

theorem lifted_modular(ρ A:SL(2,ℤ))(z:ℍ){u1 u3:ℝ}(U:0<u1)(W:0<u3):
    (∑'v,powerMode ρ (A•z) (u1,2,u3) v)=
      ∑'v,powerMode (ρ*A) z (u1,2,u3) v:=by
  rw [←actual_gamma_lift ρ (A•z) U W,←actual_gamma_lift (ρ*A) z U W]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [theta_covariance]

#print axioms source_power
#print axioms lifted_modular
end AdS5CFT4.Localization.DyonicSchwinger
