import AdS5CFT4.Gauge.IIBSingletThreeFormWedge
import AdS5CFT4.Moduli.D3VolumeWarpFlux
/-! Exact nonlinear NS/RR form equations for the singlet external
two-form sector on the regular conformal coordinate chart, with
dynamic breathing U and axio-dilaton. Primary physical input IIB
arXiv:1905.06861 (A3), d(e⁻ᵠ*H)=eᵠ dχ∧*F+F∧F₅ and
d(eᵠ*F)=−H∧F₅. F=dC−χH. The fixed magnetic amplitude is the
one already derived from five-form selfduality and measured flux,
not a mass inserted into the reduced equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Gauge.IIBProduct.ThreeForm.Bianchi (scalarWedge modifiedThree)

theorem fixed_magnetic_density(L b U:ℝ):
    AdS5CFT4.Moduli.VolumeWarp.fluxAmplitude L U*(warpedS b U)^5=(4/L)*b^5:=by
  unfold AdS5CFT4.Moduli.VolumeWarp.fluxAmplitude warpedS
  rw [mul_pow,←exp_natCast_mul]
  have E:exp (-5*U)*exp (5*U)=1:=by rw [←exp_add];simp
  calc _=(4/L)*b^5*(exp (-5*U)*exp (5*U)):=by push_cast;ring
       _=_:=by rw [E,mul_one]

theorem electric_overlap(I:Slot)(hi:I.card=3):
    rrWedgeSign RR.aSet (AdS5CFT4.Protected.KK.ThreeForm.join I ∅)=0:=
  rr_overlap I ∅ (Or.inl ⟨hi,rfl⟩)

def originalNSRR(a b U φ:X5→ℝ)(χ:X5→ℂ)(L:ℝ)(H F:Field)(x:ProductChart):Prop:=
  (∀I J:Slot,d10 (originalWeightedHodge a b U φ (-1) H) x I J=
    axionWedge10 χ (originalWeightedHodge a b U φ 1 F) x I J+actualMagneticWedge L F b x I J) ∧
  (∀I J:Slot,d10 (originalWeightedHodge a b U φ 1 F) x I J= -actualMagneticWedge L H b x I J)

def reducedNSRR(a U φ:X5→ℝ)(χ:X5→ℂ)(L:ℝ)(H F:Field)(x:X5):Prop:=
  (∀I:Slot,I.card=3→d5 (weightedExternalStar a U φ (-1) H) x I=
    scalarWedge χ (weightedExternalStar a U φ 1 F) x I+(4/L:ℝ)*F x I)∧
  (∀I:Slot,I.card=3→d5 (weightedExternalStar a U φ 1 F) x I= -(4/L:ℝ)*H x I)

theorem actual_nonlinear_forms(a b U φ:X5→ℝ)(χ:X5→ℂ)(L:ℝ)(H F:Field)(x:ProductChart)
    (ha:∀x,0<a x)(hb:∀y,0<b y)(hc:DifferentiableAt ℝ χ x.1)
    (hH:smoothAt (weightedExternalStar a U φ (-1) H) x.1)
    (hF:smoothAt (weightedExternalStar a U φ 1 F) x.1)
    (hB:smoothAt (sphereVolume b) x.2):
    originalNSRR a b U φ χ L H F x↔reducedNSRR a U φ χ L H F x.1:=by
  unfold originalNSRR reducedNSRR
  simp_rw [actual_d_weighted_hodge a b U φ (-1) H ha hb x _ _ hH hB,
    actual_d_weighted_hodge a b U φ 1 F ha hb x _ _ hF hB,
    actual_hodge_split a b U φ 1 F ha hb,actual_axion_wedge χ _ _ x _ _ hc,
    magnetic_source_split L F b x,magnetic_source_split L H b x]
  constructor
  · rintro ⟨ns,rr⟩
    refine ⟨?_,?_⟩
    · intro I hi
      have K:=ns I univ
      simp only [productField,hi,Finset.card_univ,show Fintype.card Idx=5 by decide,and_self,if_true] at K
      have E:(d5 (weightedExternalStar a U φ (-1) H) x.1 I-
        (scalarWedge χ (weightedExternalStar a U φ 1 F) x.1 I+(4/L:ℝ)*F x.1 I))*
        sphereVolume b x.2 univ=0:=by linear_combination K
      exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (sphere_volume_nonzero (hb x.2)))
    · intro I hi
      have K:=rr I univ
      simp only [productField,hi,Finset.card_univ,show Fintype.card Idx=5 by decide,and_self,if_true] at K
      have E:(d5 (weightedExternalStar a U φ 1 F) x.1 I+(4/L:ℝ)*H x.1 I)*
        sphereVolume b x.2 univ=0:=by linear_combination K
      have R: d5 (weightedExternalStar a U φ 1 F) x.1 I+(4/L:ℝ)*H x.1 I=0:=
        (mul_eq_zero.mp E).resolve_right (sphere_volume_nonzero (hb x.2))
      linear_combination R
  · rintro ⟨ns,rr⟩
    constructor
    · intro I J
      by_cases h:I.card=3∧J.card=5
      · simp only [productField,h,and_self,if_true,ns I h.1]
        ring
      · simp only [productField,h,if_false,add_zero]
    · intro I J
      by_cases h:I.card=3∧J.card=5
      · simp only [productField,h,and_self,if_true,rr I h.1]
        ring
      · simp only [productField,h,if_false,neg_zero]

#print axioms fixed_magnetic_density
#print axioms electric_overlap
#print axioms actual_nonlinear_forms
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
