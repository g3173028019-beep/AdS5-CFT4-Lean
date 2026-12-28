import AdS5CFT4.Protected.CompactBFVariation
import AdS5CFT4.Gauge.IIBSingletThreeFormWarp
/-! Independent actual five-dimensional first variation, now allowing
space-dependent U, φ and χ. The previous compact BF representative
treated constant weights and independent dB,dC. Here F=dC−χ dB
and the weights are the original metric-reduction e^(20U/3±φ).
The BF density is m C∧dB, m=4/L from fixed F5, modulo a boundary
representative. This action is an EOM-consistent selected local
classical action (not a derivation of global RR differential-cohomology
or a naive substitution of self-dual F5 into its pseudo-action). -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot aScale hScale sort5 before basis)
open AdS5CFT4.Protected.KK.ThreeForm.CompactBF (RealField RealCoeff dR starR realPair realWedge
  slotShift realPair_jet realWedge_jet actual_shift_curl actual_pair_wedge
  wedge4 actual_top_Leibniz)
abbrev X5:=AdS5CFT4.Protected.KK.ThreeForm.Chart

def fluxR(χ:X5→ℝ)(B C:RealField):RealField:=fun x I=>dR C x I-χ x*dR B x I
def weight(U φ:X5→ℝ)(sig:ℝ)(x:X5):ℝ:=exp (20*U x/3+sig*φ x)
def starWeight(L:ℝ)(U φ:X5→ℝ)(sig:ℝ)(H:RealField):RealField:=
  fun x I=>weight U φ sig x*starR L 3 H x I
def modifiedVariation(χ:X5→ℝ)(V W:RealField):RealField:=fluxR χ V W

theorem actual_modified_shift(χ:X5→ℝ)(B C V W:RealField)(x:X5)(t:ℝ)
    (hB:∀I,DifferentiableAt ℝ (fun y=>B y I) x)(hC:∀I,DifferentiableAt ℝ (fun y=>C y I) x)
    (hV:∀I,DifferentiableAt ℝ (fun y=>V y I) x)(hW:∀I,DifferentiableAt ℝ (fun y=>W y I) x):
    fluxR χ (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift B V t) (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift C W t) x=slotShift (fluxR χ B C x) (fluxR χ V W x) t:=by
  funext I
  unfold fluxR slotShift
  rw [actual_shift_curl B V t x hB hV,actual_shift_curl C W t x hC hW]
  simp
  ring

def actionDensity(L:ℝ)(U φ χ:X5→ℝ)(B C:RealField)(x:X5):ℝ:=
  -(weight U φ (-1) x/2)*realPair (aScale L x) 3 (dR B x) (dR B x)-
    (weight U φ 1 x/2)*realPair (aScale L x) 3 (fluxR χ B C x) (fluxR χ B C x)+
    (4/L)*realWedge (C x) (dR B x)

def actionVariation(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5):ℝ:=
  -weight U φ (-1) x*realPair (aScale L x) 3 (dR V x) (dR B x)-
    weight U φ 1 x*realPair (aScale L x) 3 (fluxR χ V W x) (fluxR χ B C x)+
    (4/L)*(realWedge (W x) (dR B x)+realWedge (C x) (dR V x))

theorem actual_nonlinear_density_variation(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5)
    (hB:∀I,DifferentiableAt ℝ (fun y=>B y I) x)(hC:∀I,DifferentiableAt ℝ (fun y=>C y I) x)
    (hV:∀I,DifferentiableAt ℝ (fun y=>V y I) x)(hW:∀I,DifferentiableAt ℝ (fun y=>W y I) x):
    HasDerivAt (fun t=>actionDensity L U φ χ (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift B V t) (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift C W t) x)
       (actionVariation L U φ χ B C V W x) 0:=by
  have E:(fun t=>actionDensity L U φ χ (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift B V t) (AdS5CFT4.Protected.KK.ThreeForm.CompactBF.shift C W t) x)=
    fun t:ℝ=> -(weight U φ (-1) x/2)*realPair (aScale L x) 3
      (slotShift (dR B x) (dR V x) t) (slotShift (dR B x) (dR V x) t)-
      (weight U φ 1 x/2)*realPair (aScale L x) 3
      (slotShift (fluxR χ B C x) (fluxR χ V W x) t) (slotShift (fluxR χ B C x) (fluxR χ V W x) t)+
      (4/L)*realWedge (slotShift (C x) (W x) t) (slotShift (dR B x) (dR V x) t):=by
    funext t
    unfold actionDensity
    rw [actual_modified_shift χ B C V W x t hB hC hV hW,actual_shift_curl B V t x hB hV]
    rfl
  rw [E]
  have A:=(realPair_jet (aScale L x) 3 (dR B x) (dR V x)).const_mul (-(weight U φ (-1) x/2))
  have D:=(realPair_jet (aScale L x) 3 (fluxR χ B C x) (fluxR χ V W x)).const_mul (weight U φ 1 x/2)
  have S:=(realWedge_jet (C x) (W x) (dR B x) (dR V x)).const_mul (4/L)
  apply ((A.fun_sub D).fun_add S).congr_deriv
  unfold actionVariation
  ring

theorem pair_sub_mul(a:ℝ)(p:ℕ)(q:ℝ)(h f c:RealCoeff):
    realPair a p (fun I=>h I-q*f I) c=realPair a p h c-q*realPair a p f c:=by
  unfold realPair
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro I _
  split_ifs <;>ring

theorem wedge_left_mul(q:ℝ)(H F:RealCoeff):
    realWedge (fun I=>q*H I) F=q*realWedge H F:=by
  unfold realWedge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro I _
  split_ifs <;>ring

theorem actual_weighted_wedge(L:ℝ)(U φ:X5→ℝ)(sig:ℝ)(H D:RealField)(x:X5):
    weight U φ sig x*realPair (aScale L x) 3 (D x) (H x)=
      realWedge (starWeight L U φ sig H x) (D x):=by
  rw [actual_pair_wedge L D H x]
  unfold starWeight
  rw [wedge_left_mul]

def scalarMultiple(χ:X5→ℝ)(H:RealField):RealField:=fun x I=>χ x*H x I

theorem actual_action_wedges(L:ℝ)(U φ χ:X5→ℝ)(B C V W:RealField)(x:X5):
    actionVariation L U φ χ B C V W x=
      -realWedge (starWeight L U φ (-1) (dR B) x) (dR V x)-
      realWedge (starWeight L U φ 1 (fluxR χ B C) x) (dR W x)+
      realWedge (scalarMultiple χ (starWeight L U φ 1 (fluxR χ B C)) x) (dR V x)+
      (4/L)*(realWedge (W x) (dR B x)+realWedge (C x) (dR V x)):=by
  unfold actionVariation
  rw [neg_mul,actual_weighted_wedge L U φ (-1) (dR B) (dR V) x]
  have E:fluxR χ V W x=fun I=>dR W x I-χ x*dR V x I:=rfl
  rw [E,pair_sub_mul]
  rw [show weight U φ 1 x*(realPair (aScale L x) 3 (dR W x) (fluxR χ B C x)-
      χ x*realPair (aScale L x) 3 (dR V x) (fluxR χ B C x))=
      weight U φ 1 x*realPair (aScale L x) 3 (dR W x) (fluxR χ B C x)-
      χ x*(weight U φ 1 x*realPair (aScale L x) 3 (dR V x) (fluxR χ B C x)) by ring]
  simp_rw [actual_weighted_wedge L U φ]
  unfold scalarMultiple
  rw [wedge_left_mul]
  ring

#print axioms actual_nonlinear_density_variation
#print axioms actual_action_wedges
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Action
