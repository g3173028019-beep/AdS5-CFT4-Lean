import AdS5CFT4.Gauge.IIBSingletThreeFormEuler
/-! Selected real local variational principle and nondegenerate
exterior Euler readout. Actual variations of two-form potentials
are arbitrary real coefficient fields. No global integration or
boundary gauge choice is inferred from this local identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot sort5)
open AdS5CFT4.Protected.KK.ThreeForm.CompactBF (RealField RealCoeff dR realWedge wedge_eom_cancel)
open AdS5CFT4.Protected.KK.ThreeForm.CompactBF (shift)

theorem wedge_detects_three(T:RealCoeff):
    (∀V:RealCoeff,realWedge V T=0) ↔ ∀I:Slot,I.card=3→T I=0:=by
  constructor
  · intro H I hi
    let V:RealCoeff:=fun J=>if J=Iᶜ then 1 else 0
    have K:=H V
    unfold realWedge V at K
    have cc:Iᶜ.card=2:=by simp [card_compl,hi]
    have D:(∑J:Slot,if J.card=2 then (sort5 J Jᶜ:ℝ)*(if J=Iᶜ then 1 else 0)*T Jᶜ else 0)=
        (sort5 Iᶜ I:ℝ)*T I:=by
      have W:(fun J:Slot=>if J.card=2 then
        (sort5 J Jᶜ:ℝ)*(if J=Iᶜ then 1 else 0)*T Jᶜ else 0)=
        fun J:Slot=>if J=Iᶜ then (sort5 J Jᶜ:ℝ)*T Jᶜ else 0:=by
        funext J;by_cases h:J=Iᶜ <;>simp [h,cc]
      rw [W];simp
    rw [D] at K
    have n:(sort5 Iᶜ I:ℝ)≠0:=by
      unfold sort5
      exact_mod_cast pow_ne_zero _ (by norm_num:(-1:ℤ)≠0)
    exact (mul_eq_zero.mp K).resolve_left n
  · intro H V
    unfold realWedge
    apply Finset.sum_eq_zero
    intro J _
    by_cases h:J.card=2
    · simp [h,H Jᶜ (by simp [card_compl,h])]
    · simp [h]

theorem both_local_Euler_detect(N R:RealCoeff):
    (∀V W:RealCoeff,realWedge V N+realWedge W R=0)↔
      (∀I:Slot,I.card=3→N I=0)∧(∀I:Slot,I.card=3→R I=0):=by
  rw [←wedge_detects_three N,←wedge_detects_three R]
  have Z(T:RealCoeff):realWedge 0 T=0:=by simp [realWedge]
  constructor
  · intro H
    exact ⟨fun V=>by simpa [Z] using H V 0,fun W=>by simpa [Z] using H 0 W⟩
  · rintro ⟨A,B⟩ V W
    rw [A,B,add_zero]

theorem actual_reduced_action_stationary(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5)
    (hB:∀I,DifferentiableAt ℝ (fun y=>B y I) x)(hC:∀I,DifferentiableAt ℝ (fun y=>C y I) x)
    (hV:∀I,DifferentiableAt ℝ (fun y=>V y I) x)(hW:∀I,DifferentiableAt ℝ (fun y=>W y I) x)
    (hχ:DifferentiableAt ℝ χ x)
    (hH:∀I,DifferentiableAt ℝ (fun y=>Hstar L U φ B y I) x)
    (hF:∀I,DifferentiableAt ℝ (fun y=>Fstar L U φ χ B C y I) x)
    (physical:∀I:Slot,I.card=3→
       dR (Hstar L U φ B) x I=realScalarWedge χ (Fstar L U φ χ B C) x I+(4/L)*fluxR χ B C x I ∧
       dR (Fstar L U φ χ B C) x I= -(4/L)*dR B x I):
    HasDerivAt (fun t=>actionDensity L U φ χ
      (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift B V t)
      (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift C W t) x)
      (boundaryTerm L U φ χ B C V W x) 0:=by
  have E:=actual_nonlinear_density_variation L U φ χ B C V W x hB hC hV hW
  rw [true_nonlinear_euler_boundary L U φ χ B C V W x hC hV hW hχ hH hF] at E
  have R:∀I:Slot,I.card=3→nsEuler L U φ χ B C x I=0∧rrEuler L U φ χ B C x I=0:=
    fun I hi=>(true_euler_equals_reduced_forms L U φ χ B C x I hχ hF).mpr (physical I hi)
  have D:realWedge (V x) (nsEuler L U φ χ B C x)+
      realWedge (W x) (rrEuler L U φ χ B C x)=0:=
    (both_local_Euler_detect _ _).mpr ⟨fun I hi=>(R I hi).1,fun I hi=>(R I hi).2⟩ _ _
  rw [D,zero_add] at E
  exact E

#print axioms wedge_detects_three
#print axioms both_local_Euler_detect
#print axioms actual_reduced_action_stationary
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
