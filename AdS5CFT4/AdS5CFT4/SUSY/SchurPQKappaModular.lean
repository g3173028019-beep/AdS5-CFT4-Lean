import AdS5CFT4.SUSY.SchurPQChargePhase
/-! The compensating half-phase maps the actual protected real
Killing seed space under the classical charge/background SL(2,Z)
transformation. Positive-radius sheets use the same Einstein
geometry. This gives a classical covariance of the physically
normalized probe and its independently checked charge tension;
it is not an operator-level quantum S-duality theorem. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.Moduli

lemma modular_phase_half(M:SL(2,ℤ))(τ:ℍ):
 ∃u:ℂ,u≠0 ∧ (unitPhase (denom M τ))⁻¹*star u=u:=by
 apply half_phase
 rw [norm_inv,norm_unitPhase (denom_ne_zero _ _),inv_one]

theorem charge_modular_intertwine(M:SL(2,ℤ))(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0)
 {u:ℂ}(hu:(unitPhase (denom M τ))⁻¹*star u=u)(v:V16):
 phaseQ (chargePhase (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ)) (u • v)=
 u • phaseQ (chargePhase p q τ) v:=by
 rw [chargePhase_SL2Z M p q τ h,phaseQ,Q_complex_smul,smul_smul,phaseQ,smul_smul,
  div_eq_mul_inv,mul_assoc,hu,mul_comm]

theorem charge_modular_fixed(M:SL(2,ℤ))(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0)
 {u:ℂ}(h0:u≠0)(hu:(unitPhase (denom M τ))⁻¹*star u=u)(v:V16):
 u • v∈ phaseFixed (chargePhase (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ))
 ↔ v∈phaseFixed (chargePhase p q τ):=by
 change phaseQ _ (u • v)=u • v ↔ phaseQ _ v=v
 rw [charge_modular_intertwine M p q τ h hu]
 constructor
 · intro E
   have F:=congrArg (fun x:V16=>u⁻¹ • x) E
   simpa only [smul_smul,inv_mul_cancel₀ h0,one_smul] using F
 · intro E; rw [E]

/-- Joint geometry, independently derived physical tension, and
actual spinorial projector covariance for one nonzero charge. -/
theorem charge_modular_sheet(M:SL(2,ℤ))(p q:ℤ)(τ:ℍ)(h:p≠0 ∨ q≠0)
 {L:ℝ}(hL:0<L):
 einsteinTensionSq (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ)=einsteinTensionSq p q τ ∧
 ∃u:ℂ,u≠0 ∧ ∀f:V16,
  (∀t z:ℝ,0<z→pqκ p q τ L z (packed f (f1x t) z)=packed f (f1x t) z) ↔
  (∀t z:ℝ,0<z→pqκ (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ) L z
     (packed (u • f) (f1x t) z)=packed (u • f) (f1x t) z):=by
 refine ⟨einstein_tension_SL2Z M p q τ,?_⟩
 obtain ⟨u,h0,hu⟩:=modular_phase_half M τ
 refine ⟨u,h0,fun f=>?_⟩
 rw [charge_sheet_projection p q τ hL,
     charge_sheet_projection (M 0 0*p+M 0 1*q) (M 1 0*p+M 1 1*q) (M • τ) hL,
     charge_modular_fixed M p q τ h h0 hu]

/-- At the same oriented tangent two-plane, different charge
phases cannot preserve any common nonzero seed. For parallel
mutually nonlocal charges, one must not add their 16-real counts
as if the projections were independent identities. -/
theorem same_sheet_distinct_phase(c d:ℂ)(h:c≠d)(f:V16)
 (A:f∈phaseFixed c)(B:f∈phaseFixed d):f=0:=by
 have E:phaseQ c f=phaseQ d f:=A.trans B.symm
 have H:(c-d) • f1Q f=0:=by rw [sub_smul,←phaseQ,←phaseQ,E,sub_self]
 have F:f1Q f=0:=(smul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr h)
 rw [←f1Q_invol f,F,show f1Q (0:V16)=0 from Qlinear.map_zero]
#print axioms charge_modular_fixed
#print axioms charge_modular_sheet
#print axioms same_sheet_distinct_phase
end AdS5CFT4.SUSY.IIBSpin
