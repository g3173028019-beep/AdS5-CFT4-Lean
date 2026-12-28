import AdS5CFT4.Protected.IIBThreeFormChiralModes
import AdS5CFT4.Protected.IIBInternalHodge
import Mathlib.Logic.Equiv.Fin.Rotate
/-! Selected Lorentzian↔Euclidean algebraic Wick rotation with explicit
coordinate ordering. Euclidean axes are (z,t_E,x₁,x₂,x₃), Lorentz axes
(t_L,x₁,x₂,x₃,z), and dt_L=−i dt_E. Moving the radial axis through an
increasing slot contributes its genuine permutation sign; the Wick
factor also distinguishes whether the time axis is included. The
complex Hodge operation satisfies W(*_L)=−i *_E W and W(i*ₗ)=*_E W.
This is not a claim of global analytic continuation of arbitrary fields. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Wick
open Finset Complex
open AdS5CFT4.Protected.KK.InternalTwo (GI gi gint map_gint map_gi)
open scoped BigOperators
def axisMap:Idx≃Idx:=(finRotate 5).symm
def lorSlot(E:Slot):Slot:=E.map axisMap.toEmbedding
def wickWeightGI(E:Slot):GI:=
 gint (if (0:Idx)∈E then (-1)^(E.card-1) else 1)*(if (1:Idx)∈E then -gi else 1)
def wickWeight(E:Slot):ℂ:=GaussianInt.toComplex (wickWeightGI E)
def pull(C:Coeff):Coeff:=fun E=>wickWeight E*C (lorSlot E)
set_option maxRecDepth 6000 in
lemma complement_lor:∀E:Slot,lorSlot Eᶜ=(lorSlot E)ᶜ:=by decide +kernel
set_option maxRecDepth 6000 in
lemma hodge_sign:∀E:Slot,
 wickWeightGI E*gint (signA (lorSlot E)ᶜ)= -(gi*gint (sort5 Eᶜ E)*wickWeightGI Eᶜ):=by decide +kernel
lemma hodge_scalar(E:Slot):wickWeight E*(signA (lorSlot E)ᶜ:ℂ)=
 -(Complex.I*(sort5 Eᶜ E:ℂ)*wickWeight Eᶜ):=by
 have H:=congrArg GaussianInt.toComplex (hodge_sign E)
 simpa only [map_neg,map_mul,map_gint,map_gi,wickWeight] using H
def starE(a:ℝ)(p:ℕ)(C:Coeff):Coeff:=fun E=>(hScale a p:ℂ)*(sort5 Eᶜ E:ℂ)*C Eᶜ
theorem actual_wick_Hodge(a:ℝ)(p:ℕ)(C:Coeff)(E:Slot):
 pull (starA a p C) E= -(Complex.I*starE a p (pull C) E):=by
 unfold pull starA starE
 dsimp only
 rw [complement_lor]
 linear_combination (hScale a p:ℂ)*C (lorSlot E)ᶜ*hodge_scalar E
-- For tensor components analytic continuation of the scalar argument
-- is a distinct premise. This theorem gives the exact algebraic sign
-- on the Lorentz i-star equation itself.
theorem mass_sign(a:ℝ)(p:ℕ)(C:Coeff)(E:Slot)(m:ℝ)(B:Coeff)
 (h:Complex.I*starA a p C (lorSlot E)=(m:ℂ)*B (lorSlot E)):
 starE a p (pull C) E=(m:ℂ)*pull B E:=by
 have A:=actual_wick_Hodge a p C E
 change wickWeight E*starA a p C (lorSlot E)= -(Complex.I*starE a p (pull C) E) at A
 change starE a p (pull C) E=(m:ℂ)*(wickWeight E*B (lorSlot E))
 have H:=Complex.I_mul_I
 linear_combination -Complex.I*A+wickWeight E*h+starE a p (pull C) E*H

def eBoundary(E:Slot):Prop:=E.card=2∧(0:Idx)∉E
instance(E:Slot):Decidable (eBoundary E):=by unfold eBoundary;infer_instance
def eOther(E:Slot):Slot:=Eᶜ.erase 0
def eBoundaryStar(v:Coeff):Coeff:=fun E=>(sort5 Eᶜ E:ℂ)*v (eOther E)
set_option maxRecDepth 6000 in
lemma boundary_slots:∀E:Slot,eBoundary E→isBoundary (lorSlot E) ∧ lorSlot (eOther E)=boundaryOther (lorSlot E):=by decide +kernel
set_option maxRecDepth 6000 in
lemma boundary_sign:∀E:Slot,eBoundary E→
 wickWeightGI E*gi*gint (signA (lorSlot E)ᶜ)=gint (sort5 Eᶜ E)*wickWeightGI (eOther E):=by decide +kernel
lemma actual_wick_boundary(v:Coeff)(E:Slot)(h:eBoundary E):
 pull (fun K=>Complex.I*boundaryStar v K) E=eBoundaryStar (pull v) E:=by
 have S:=congrArg GaussianInt.toComplex (boundary_sign E h)
 simp only [map_mul,map_gint,map_gi,wickWeight] at S
 change wickWeight E*Complex.I*(signA (lorSlot E)ᶜ:ℂ)=(sort5 Eᶜ E:ℂ)*wickWeight (eOther E) at S
 unfold pull boundaryStar eBoundaryStar
 dsimp only
 rw [(boundary_slots E h).2]
 linear_combination v (boundaryOther (lorSlot E))*S
theorem plus_to_euclidean(v:Coeff)(E:Slot)(h:eBoundary E):
 eBoundaryStar (pull (chirPlus v)) E=pull (chirPlus v) E:=by
 rw [←actual_wick_boundary _ _ h]
 unfold pull
 dsimp only
 rw [plus_eigen v _ (boundary_slots E h).1]
theorem minus_to_euclidean(v:Coeff)(E:Slot)(h:eBoundary E):
 eBoundaryStar (pull (chirMinus v)) E= -(pull (chirMinus v) E):=by
 rw [←actual_wick_boundary _ _ h]
 unfold pull
 dsimp only
 rw [minus_eigen v _ (boundary_slots E h).1,mul_neg]
end AdS5CFT4.Protected.KK.ThreeForm.Wick
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.actual_wick_Hodge
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.mass_sign
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.plus_to_euclidean
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Wick.minus_to_euclidean
