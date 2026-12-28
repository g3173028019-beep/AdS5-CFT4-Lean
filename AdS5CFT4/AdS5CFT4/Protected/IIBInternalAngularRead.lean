import AdS5CFT4.Protected.IIBInternalSphereFrame
import AdS5CFT4.Protected.IIBInternalScalarMass
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
/-! Actual coordinate curl of the internal two-form, connecting
the alternating differential form, original stereographic
metric, normalized radial/tangent reflection and finite Hodge
orientation. The selected ω=(Z^n ι_X Ω)|S⁵ has signed curl
*_S dω=-i(n+3)/L·ω in this angular chart orientation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Moduli.IIB.RR
open ThreeForm Finset Complex
open scoped BigOperators
abbrev Slot5:=ThreeForm.Slot
def ix5(I:Slot5)(n:ℕ):Idx:=((List.finRange 5).filter (fun j=>j∈I)).getD n 0
def slotVec2(I:Slot5):Fin 2→FChart:=![coordE (ix5 I 0),coordE (ix5 I 1)]
def slotVec3(I:Slot5):Fin 3→FChart:=![coordE (ix5 I 0),coordE (ix5 I 1),coordE (ix5 I 2)]
lemma basis_eq(i:Idx):ThreeForm.basis i=coordE i:=by funext j;simp [ThreeForm.basis,coordE,eq_comm]
set_option maxRecDepth 5000 in
theorem slot3_index : ∀I:Slot5,I.card=3→
 (univ.image (fun i:Fin 3=>ix5 I i.val))=I ∧
 Function.Injective (fun i:Fin 3=>ix5 I i.val):=by decide
set_option maxRecDepth 5000 in
theorem slot3_erase : ∀I:Slot5,I.card=3→∀i:Fin 3,
 before I (ix5 I i.val)=i.val ∧
 (I.erase (ix5 I i.val)).card=2 ∧
 (![ix5 (I.erase (ix5 I i.val)) 0,ix5 (I.erase (ix5 I i.val)) 1]:Fin 2→Idx)=
 Fin.removeNth i ![ix5 I 0,ix5 I 1,ix5 I 2]:=by decide
lemma slot3_read(I:Slot5)(i:Fin 3):slotVec3 I i=coordE (ix5 I i.val):=by fin_cases i <;>rfl
lemma slot3_removed(I:Slot5)(h:I.card=3)(i:Fin 3):
 slotVec2 (I.erase (ix5 I i.val))=Fin.removeNth i (slotVec3 I):=by
 have E:=(slot3_erase I h i).2.2
 funext j
 have H:=congrFun E j
 rw [Fin.removeNth_apply,slot3_read]
 have L:slotVec2 (I.erase (ix5 I i.val)) j=coordE (ix5 (I.erase (ix5 I i.val)) j.val):=by fin_cases j <;>rfl
 have CC (j:Fin 2):(![ix5 (I.erase (ix5 I i.val)) 0,ix5 (I.erase (ix5 I i.val)) 1]:Fin 2→Idx) j=ix5 (I.erase (ix5 I i.val)) j.val:=by fin_cases j <;>rfl
 have RR (k:Fin 3):(![ix5 I 0,ix5 I 1,ix5 I 2]:Fin 3→Idx) k=ix5 I k.val:=by fin_cases k <;>rfl
 rw [CC,Fin.removeNth_apply,RR] at H
 rw [L,H]
lemma cam_d5(F:FChart→FChart [⋀^Fin 2]→L[ℝ] ℂ)(y:FChart)(hF:DifferentiableAt ℝ F y)
 (I:Slot5)(hi:I.card=3):
 d5 (fun x J=>F x (slotVec2 J)) y I=extDeriv F y (slotVec3 I):=by
 obtain ⟨H,J⟩:=slot3_index I hi
 unfold d5
 conv_lhs=>rw [←H,Finset.sum_image J.injOn]
 unfold extDeriv
 rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
 apply sum_congr rfl;intro i _
 simp only [H]
 rw [(slot3_erase I hi i).1,slot3_read,←slot3_removed I hi i]
 unfold partDeriv
 rw [fderiv_continuousAlternatingMap_apply_const_apply hF,basis_eq]
 simp [Complex.real_smul]
def angularField(n:ℕ):ThreeForm.Field:=fun y I=>internalForm n y (slotVec2 I)
lemma internal_smooth(n:ℕ)(y:FChart):DifferentiableAt ℝ (internalForm n) y:=by
 unfold internalForm
 have A: DifferentiableAt ℝ (fun y=>modeForm n (sphereMap y)) y:= (modeSmooth n _).comp y ((sphereSmooth.differentiable (by norm_num)) y)
 have B:ContDiffAt ℝ 1 (fderiv ℝ sphereMap) y:=sphereSmooth.contDiffAt.fderiv_right (by norm_num)
 exact A.continuousAlternatingMapCompContinuousLinearMap (B.differentiableAt (by norm_num))
lemma angular_smooth(n:ℕ)(y:FChart):smoothAt (angularField n) y:=by intro I;exact (internal_smooth n y).continuousAlternatingMap_apply_const _
def lift5:Idx↪Axis:=⟨Fin.succ,Fin.succ_injective _⟩
def normalSlot(I:Slot5):Slot:=insert 0 (I.map lift5)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem normal_slot : ∀I:Slot5,I.card=2→
 (normalSlot I).card=3 ∧ (normalSlot I)ᶜ=(Iᶜ).map lift5 ∧
 ix (normalSlot I) 0=0 ∧ ix (normalSlot I) 1=(ix5 I 0).succ ∧ ix (normalSlot I) 2=(ix5 I 1).succ ∧
 ix (normalSlot I)ᶜ 0=(ix5 Iᶜ 0).succ ∧ ix (normalSlot I)ᶜ 1=(ix5 Iᶜ 1).succ ∧ ix (normalSlot I)ᶜ 2=(ix5 Iᶜ 2).succ ∧
 swapSign (normalSlot I)ᶜ (normalSlot I)= -(signS Iᶜ):=by decide
lemma coordinate_h(n:ℕ)(y:FChart)(I:Slot5)(hi:I.card=2):
 angularField n y I=((2/den y:ℝ):ℂ)^2*(Zx (sphereMap y))^n*reflectionOmega (normalSlot I) (reflectionW y):=by
 obtain ⟨_,_,E0,E1,E2,_,_,_,_⟩:=normal_slot I hi
 unfold angularField internalForm modeForm
 simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
   ContinuousAlternatingMap.curryLeft_apply_apply,smul_eq_mul]
 have E:Matrix.vecCons (sphereMap y) ((fderiv ℝ sphereMap y) ∘ slotVec2 I)=
   ![rCol (reflectionW y) (ix (normalSlot I) 0),(2/den y) • rCol (reflectionW y) (ix (normalSlot I) 1),
      (2/den y) • rCol (reflectionW y) (ix (normalSlot I) 2)]:=by
   funext i;fin_cases i
   · simpa [E0] using radius_reflection y
   · simpa [slotVec2,E1] using tangent_reflection y (ix5 I 0)
   · simpa [slotVec2,E2] using tangent_reflection y (ix5 I 1)
 rw [E,←actual_reflection]
 rw [omegaCam_read,omegaCam_read]
 simp only [map_smul,Complex.real_smul]
 ring
lemma coordinate_dh(n:ℕ)(y:FChart)(I:Slot5)(hi:I.card=2):
 d5 (angularField n) y Iᶜ=
 ((n:ℂ)+3)*((2/den y:ℝ):ℂ)^3*(Zx (sphereMap y))^n*reflectionOmega (normalSlot I)ᶜ (reflectionW y):=by
 unfold angularField
 rw [cam_d5 _ _ (internal_smooth n y) Iᶜ (by simp [card_compl,hi]),actual_sphere_ext]
 obtain ⟨_,_,_,_,_,E0,E1,E2,_⟩:=normal_slot I hi
 simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
 have E:((fderiv ℝ sphereMap y) ∘ slotVec3 Iᶜ)=
 ![(2/den y) • rCol (reflectionW y) (ix (normalSlot I)ᶜ 0),
   (2/den y) • rCol (reflectionW y) (ix (normalSlot I)ᶜ 1),
   (2/den y) • rCol (reflectionW y) (ix (normalSlot I)ᶜ 2)]:=by
   funext i;fin_cases i
   · simpa [slotVec3,E0] using tangent_reflection y (ix5 Iᶜ 0)
   · simpa [slotVec3,E1] using tangent_reflection y (ix5 Iᶜ 1)
   · simpa [slotVec3,E2] using tangent_reflection y (ix5 Iᶜ 2)
 rw [E,←actual_reflection,omegaCam_read,omegaCam_read]
 simp only [map_smul,Complex.real_smul]
 ring
lemma sScale_den(L:ℝ)(y:FChart):sScale L y=2*L/den y:=by
 unfold sScale den δdot;congr 2;apply sum_congr rfl;intro i _;ring
/-- True selected chiral coexact internal two-form eigenmode: the
actual exterior derivative and Hodge are connected at every
stereographic point, not just at a chosen tangent plane. -/
theorem actual_internal_curl{L:ℝ}(hL:0<L)(n:ℕ)(y:FChart)(I:Slot5)(hi:I.card=2):
 starFieldS L 3 (d5 (angularField n)) y I=
 Complex.I*((-((n:ℝ)+3)/L:ℝ):ℂ)*angularField n y I:=by
 have H:=normal_slot I hi
 have E:=reflected_star (normalSlot I) H.1 (reflectionW y) (by rw [q_reflection];exact (den_pos y).ne')
 rw [H.2.2.2.2.2.2.2.2] at E
 unfold starFieldS starS
 rw [coordinate_dh n y I hi,coordinate_h n y I hi]
 have C:hScale (sScale L y) 3=den y/(2*L):=by
   rw [sScale_den];unfold hScale;field_simp [(den_pos y).ne',hL.ne']
 rw [C]
 have F:(signS Iᶜ:ℂ)*reflectionOmega (normalSlot I)ᶜ (reflectionW y)= -(Complex.I*reflectionOmega (normalSlot I) (reflectionW y)):=by
   push_cast at E;linear_combination -E
 calc _=(((den y/(2*L):ℝ):ℂ)*((n:ℂ)+3)*((2/den y:ℝ):ℂ)^3*(Zx (sphereMap y))^n)*
     ((signS Iᶜ:ℂ)*reflectionOmega (normalSlot I)ᶜ (reflectionW y)):=by ring
  _=_:=by rw [F];push_cast;field_simp [(show (L:ℂ)≠0 by exact_mod_cast hL.ne'),(show (den y:ℂ)≠0 by exact_mod_cast (den_pos y).ne')] <;>ring

end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.cam_d5
#print axioms AdS5CFT4.Protected.KK.InternalTwo.actual_internal_curl
