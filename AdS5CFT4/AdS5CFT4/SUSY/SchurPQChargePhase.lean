import AdS5CFT4.SUSY.SchurPQKappaPhase
import AdS5CFT4.Moduli.ChargeCovariance
/-! Actual phase of the charged string worldsheet tension, in the
same charge convention as the independently checked DBI Legendre
transform. Cederwall–Townsend uses p+qτ; reversing their RR charge
q gives our p−qτ. Their Φ has an overall constant −i gauge phase;
calibrate the constant U(1) frame to the F1 projector already used.
The Einstein tension contains the extra positive real τ₂^(-1/2),
which has no effect on this phase. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.Moduli

lemma charge_nonzero(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0):
 chargePeriod p q τ≠0:=by
 intro H
 have E:-(q:ℝ)*τ.im=0:=by
  have F:=congrArg Complex.im H
  simpa [chargePeriod,Complex.sub_im,Complex.mul_im] using F
 have hq:q=0:=by
  have G:(q:ℝ)=0:=neg_eq_zero.mp ((mul_eq_zero.mp E).resolve_right τ.im_pos.ne')
  exact_mod_cast G
 have hp:p=0:=by
  rw [hq,chargePeriod] at H
  simpa using H
 exact h.elim (fun h=>h hp) (fun h=>h hq)

def unitPhase(z:ℂ):ℂ:=z/(‖z‖:ℂ)
lemma norm_unitPhase{z:ℂ}(hz:z≠0):‖unitPhase z‖=1:=by
 rw [unitPhase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)]
lemma unitPhase_nonzero{z:ℂ}(hz:z≠0):unitPhase z≠0:=by
 intro H
 have E:=norm_unitPhase hz
 rw [H,norm_zero] at E
 norm_num at E
lemma unitPhase_div(z w:ℂ)(hz:z≠0)(hw:w≠0):
 unitPhase (z/w)=unitPhase z/unitPhase w:=by
 unfold unitPhase
 rw [norm_div]
 push_cast
 have A:((‖z‖:ℝ):ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
 have B:((‖w‖:ℝ):ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hw
 field_simp [hz,hw,A,B]

def chargePhase(p q:ℤ)(τ:ℍ):ℂ:=unitPhase (chargePeriod p q τ)
def pqκ(p q:ℤ)(τ:ℍ)(L z:ℝ)(v:V32):V32:=phaseκ (chargePhase p q τ) L z v

theorem chargePhase_unit(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0):
 ‖chargePhase p q τ‖=1:=norm_unitPhase (charge_nonzero p q τ h)
theorem F1_phase(τ:ℍ):chargePhase 1 0 τ=1:=by
 simp [chargePhase,unitPhase,chargePeriod]
theorem D1_phase_zero_axion(τ:ℍ)(h:τ.re=0):chargePhase 0 1 τ= -Complex.I:=by
 have E:(τ:ℂ)=(τ.im:ℂ)*Complex.I:=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,h]
 rw [chargePhase,chargePeriod,Int.cast_zero,Int.cast_one,one_mul,zero_sub,E,unitPhase,norm_neg,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg τ.im_pos.le]
 have H:((τ.im:ℝ):ℂ)≠0:=by exact_mod_cast τ.im_pos.ne'
 field_simp

theorem charge_fixed_dim(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0):
 Module.finrank ℝ (phaseFixed (chargePhase p q τ))=16:=
 phaseFixed_dim (chargePhase_unit p q τ h)
theorem charge_sheet_projection(p q:ℤ)(τ:ℍ){L:ℝ}(hL:0<L)(f:V16):
 (∀t z:ℝ,0<z→pqκ p q τ L z (packed f (f1x t) z)=packed f (f1x t) z)
 ↔ f∈phaseFixed (chargePhase p q τ):=phase_actual_projection_iff hL _ f

/-- The same actual charge period controls the independently
extremized D1+F1 DBI Hamiltonian, not a separately chosen phase. -/
theorem charged_DBI_norm(p q:ℤ)(hq:q≠0)(τ:ℍ):
 IsGreatest ((fluxHamiltonian p q τ.re τ.im) '' Set.Ioo (-1:ℝ) 1)
 ‖chargePeriod p q τ‖:=by
 have E:Real.sqrt (stringFactorSq p q τ.re τ.im)=‖chargePeriod p q τ‖:=by
  rw [←normSq_chargePeriod,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
 rw [←E]
 exact dbi_fixed_charge_tension hq _ τ.im_pos

/-- Transformation of the κ phase and the half-phase spinorial
compensator is distinct from the tension's invariant modulus. -/
theorem chargePhase_SL2Z(M:SL(2,ℤ))(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0):
 chargePhase (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ)=
 chargePhase p q τ/unitPhase (denom M τ):=by
 unfold chargePhase
 rw [transformed_period,unitPhase_div _ _ (charge_nonzero p q τ h)]
 exact denom_ne_zero _ _
#print axioms charge_nonzero
#print axioms charge_fixed_dim
#print axioms charged_DBI_norm
#print axioms chargePhase_SL2Z
end AdS5CFT4.SUSY.IIBSpin
