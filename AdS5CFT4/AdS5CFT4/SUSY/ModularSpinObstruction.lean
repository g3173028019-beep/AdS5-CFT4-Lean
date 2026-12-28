import AdS5CFT4.SUSY.ModularSpinPhase

/-! Nontrivial double-cover obstruction for the actual integral
SL(2,Z) action on classical IIB Killing spinors. At τ=i the bosonic
S fixes τ and has order four. Either physical half-phase around the
same self-dual point has fourth power −1. Thus a single-valued
spinorial lift obeying the unextended SL2Z group law cannot exist,
even without asking for continuity. This alone is not a proof of
the full quantum duality group or a global anomaly calculation. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin
open ModularGroup

theorem S_fixed:S • (UpperHalfPlane.I:ℍ)=UpperHalfPlane.I:=by
 apply UpperHalfPlane.ext
 rw [modular_S_smul]
 change (-Complex.I)⁻¹=Complex.I
 calc _=(-Complex.I)⁻¹*((-Complex.I)*Complex.I):=by
        rw [show -Complex.I*Complex.I=1 by rw [neg_mul,Complex.I_mul_I,neg_neg],mul_one]
      _=Complex.I:=by
        rw [←mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero),one_mul]

theorem S_order_four:S^4=1:=by
 rw [show S^4=(S*S)*(S*S) by noncomm_ring,S_mul_S_eq]
 simp

theorem S_spin_sq:modularSpinSq S UpperHalfPlane.I= -Complex.I:=by
 rw [modularSpinSq,denom_S,UpperHalfPlane.coe_I]
 unfold unitPhase
 rw [Complex.norm_I,Complex.ofReal_one,div_one]
 exact inv_eq_of_mul_eq_one_left (by rw [neg_mul,Complex.I_mul_I,neg_neg])

theorem S_lift_fourth{u:ℂ}(h:IsSpinLift S UpperHalfPlane.I u):u^4= -1:=by
 rw [IsSpinLift,S_spin_sq] at h
 rw [show u^4=(u^2)^2 by ring,h,neg_sq,Complex.I_sq]

theorem S_fermionic_action{u:ℂ}(h:IsSpinLift S UpperHalfPlane.I u)(f:V16):
 u • (u • (u • (u • f)))= -f:=by
 simp only [smul_smul]
 rw [show u*(u*(u*u))=u^4 by ring,S_lift_fourth h,neg_one_smul]

theorem S_lift_order_eight{u:ℂ}(h:IsSpinLift S UpperHalfPlane.I u):
 u^8=1 ∧ u^4≠1:=by
 have E:=S_lift_fourth h
 constructor
 · rw [show u^8=(u^4)^2 by ring,E];norm_num
 · rw [E];norm_num

/-- No global sign selection gives honest multiplication in SL(2,Z)
on the classical half-charge spinor phase; no branch hypothesis. -/
theorem no_unextended_spin_cocycle:
 ¬∃f:SL(2,ℤ)→ℍ→ℂ,
   (∀M τ,IsSpinLift M τ (f M τ))∧
   (∀τ,f 1 τ=1)∧
   (∀M N τ,f (M*N) τ=f M (N • τ)*f N τ):=by
 rintro ⟨f,h,id,comp⟩
 have E(n:ℕ):S^n • (UpperHalfPlane.I:ℍ)=UpperHalfPlane.I:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',mul_smul,ih,S_fixed]
 have P(n:ℕ):f (S^n) UpperHalfPlane.I=(f S UpperHalfPlane.I)^n:=by
  induction n with
  | zero=>simp [id]
  | succ n ih=>rw [pow_succ',comp,E,ih,pow_succ']
 have J:=P 4
 rw [S_order_four,id,S_lift_fourth (h _ _)] at J
 norm_num at J

#print axioms S_lift_fourth
#print axioms S_fermionic_action
#print axioms no_unextended_spin_cocycle
end AdS5CFT4.SUSY.IIBSpin
