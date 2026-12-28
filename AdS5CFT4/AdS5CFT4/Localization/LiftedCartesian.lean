import AdS5CFT4.Localization.LiftedFermions
import AdS5CFT4.Localization.InstantonJointShell
/-! # Restore the original noncompact integral after sourcing the lifted fermions
One color-singlet antisymmetric insertion is a vector partial wave; two
trace-subtracted insertions carry the symmetric traceless wave. This
follows by differentiating the actual Berezin integral before changing
to polar coordinates. The full radial factors are retained. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.LiftedCartesian
open AdS5CFT4.Moduli DInstantonProduct LiftedFermions InstantonChiSphere InstantonChiRadial InstantonJointShell
abbrev Nonzero:=(({0}:Set D3Transverse)ᶜ)
def omega (x:Nonzero):FiveSphere:=((homeomorphUnitSphereProd D3Transverse) x).1
def mixed (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (O:D3Transverse→ℝ):=
  (∫x:D3Transverse,test G (fun _ ↦1) x*O x*flat n ρ x)/cartesian n ρ (fun _ ↦1) (fun _ ↦1)
private theorem radial_dot (ν:FiveSphere) (x:Nonzero):
    transverseDot x.val ν.val=‖x.val‖*cosAngle (omega x) ν := by
  have E:=congrArg Subtype.val ((homeomorphUnitSphereProd D3Transverse).symm_apply_apply x)
  simp only [homeomorphUnitSphereProd_symm_apply_coe,homeomorphUnitSphereProd_apply_snd_coe] at E
  calc _=transverseDot (‖x.val‖ •(omega x).val) ν.val:=congrArg (fun z ↦transverseDot z ν.val) E.symm
       _=_:=by simp [omega,cosAngle,transverseDot,PiLp.smul_apply,Finset.mul_sum,mul_assoc]
theorem separated (n:ℕ) (ρ:ℝ) (G B:FiveSphere→ℝ) (F:ℝ→ℝ) (O:D3Transverse→ℝ)
    (H:∀x:Nonzero,O x.val=B (omega x)*F ‖x.val‖):
    mixed n ρ G O=angle (fun ν ↦G ν*B ν)*expect n ρ F := by
  have E (x:D3Transverse): test G (fun _ ↦1) x*O x*flat n ρ x=test (fun ν ↦G ν*B ν) F x*flat n ρ x := by
    by_cases h:x∈Nonzero
    · rw [test,dif_pos h,test,dif_pos h,H ⟨x,h⟩];unfold omega;ring
    · simp [test,h,Nonzero] at *
  unfold mixed;simp_rw [E];exact independent n ρ _ F
theorem one_wave (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (ν:FiveSphere):
    mixed n ρ G (fun x ↦one n x ν.val)=angle (fun ω ↦G ω*cosAngle ω ν)*expect n ρ (fun r ↦4*n/r) := by
  apply separated;intro x
  have X:x.val≠0:=x.property
  rw [one_value n X,radial_dot,transverseSq_norm];field_simp [(norm_pos_iff.mpr X).ne'] <;>ring
theorem two_wave (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (ν:FiveSphere):
    mixed n ρ G (fun x ↦traceless n x ν)=angle (fun ω ↦G ω*(cosAngle ω ν^2-1/6))*
       expect n ρ (fun r ↦4*n*(4*n-2)/r^2) := by
  apply separated;intro x
  have X:x.val≠0:=x.property
  rw [two_traceless n X,radial_dot,transverseSq_norm];field_simp [(norm_pos_iff.mpr X).ne'] <;>ring
#print axioms one_wave
#print axioms two_wave
end AdS5CFT4.Localization.LiftedCartesian

