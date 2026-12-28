import AdS5CFT4.SUSY.SchurPQChargePhase

/-! Physical compensating phase of IIB S-duality. Classical
IIB gravitino/supersymmetry parameter has half the local U(1)
charge of the unit complex quantity in the compensator. The
choice of sign of its square root is essential. The sign convention
is inherited from the checked p−qτ probe phase, not a new phase.
Primary physics: hep-th/9912159 and arXiv:1609.00011 §5.
-/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin

def modularSpinSq (M:SL(2,ℤ))(τ:ℍ):ℂ:=(unitPhase (denom M τ))⁻¹

lemma phase_mul(z w:ℂ)(hz:z≠0)(hw:w≠0):
 unitPhase (z*w)=unitPhase z*unitPhase w:=by
 unfold unitPhase
 rw [norm_mul]
 push_cast
 ring

lemma modular_denom_mul(M N:SL(2,ℤ))(τ:ℍ):
 denom ((M*N:SL(2,ℤ)):GL (Fin 2) ℝ) τ=denom M ((N • τ):ℍ)*denom N τ:=by
 have H:=denom_cocycle_σ (SpecialLinearGroup.mapGL ℝ M) (SpecialLinearGroup.mapGL ℝ N) τ
 change denom (SpecialLinearGroup.mapGL ℝ (M*N)) τ=
   denom (SpecialLinearGroup.mapGL ℝ M) ((SpecialLinearGroup.mapGL ℝ N) • τ:ℍ)*denom (SpecialLinearGroup.mapGL ℝ N) τ
 rw [map_mul]
 exact (by simpa [σ,SpecialLinearGroup.mapGL] using H)

theorem spin_sq_cocycle(M N:SL(2,ℤ))(τ:ℍ):
 modularSpinSq (M*N) τ=modularSpinSq M (N • τ)*modularSpinSq N τ:=by
 rw [modularSpinSq,modular_denom_mul,phase_mul _ _ (denom_ne_zero _ _) (denom_ne_zero _ _)]
 simp [modularSpinSq,mul_comm]
theorem spin_sq_one(τ:ℍ):modularSpinSq 1 τ=1:=by
 unfold modularSpinSq
 rw [show denom (1:SL(2,ℤ)) τ=1 by simpa only [map_one] using denom_one τ]
 simp [unitPhase]
lemma spin_sq_unit(M:SL(2,ℤ))(τ:ℍ):‖modularSpinSq M τ‖=1:=by
 simp [modularSpinSq,norm_inv,norm_unitPhase (denom_ne_zero _ _)]

def IsSpinLift(M:SL(2,ℤ))(τ:ℍ)(u:ℂ):Prop:=u^2=modularSpinSq M τ
lemma lift_exists(M:SL(2,ℤ))(τ:ℍ):∃u:ℂ,IsSpinLift M τ u:=by
 obtain ⟨u,H⟩:=IsAlgClosed.exists_pow_nat_eq (modularSpinSq M τ) (n:=2) (by decide)
 exact ⟨u,H⟩
lemma lift_unit{M:SL(2,ℤ)}{τ:ℍ}{u:ℂ}(h:IsSpinLift M τ u):‖u‖=1:=by
 have H:=congrArg norm h
 rw [norm_pow,spin_sq_unit] at H
 nlinarith [norm_nonneg u]
lemma lift_sign{M:SL(2,ℤ)}{τ:ℍ}{u v:ℂ}(hu:IsSpinLift M τ u)(hv:IsSpinLift M τ v):
 v=u∨v= -u:=by
 have H:u^2=v^2:=hu.trans hv.symm
 have P:(v-u)*(v+u)=0:=by linear_combination -H
 exact (mul_eq_zero.mp P).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem lift_compose{M N:SL(2,ℤ)}{τ:ℍ}{u v:ℂ}
 (hu:IsSpinLift M (N • τ) u)(hv:IsSpinLift N τ v):IsSpinLift (M*N) τ (u*v):=by
 unfold IsSpinLift at *
 rw [mul_pow,hu,hv,spin_sq_cocycle]
#print axioms spin_sq_cocycle
#print axioms lift_exists
#print axioms lift_sign
#print axioms lift_compose
end AdS5CFT4.SUSY.IIBSpin
