import AdS5CFT4.Gauge.IIBSingletThreeFormHodge
import AdS5CFT4.Gauge.IIBSingletThreeFormBianchi
/-! Actual axion wedge and RR magnetic five-volume coupling for
the external three-form field equations. The sign for 3-form
then S⁵ volume is + (F₅ then three-form would be −), consistent
with the primary IIB convention d(e^φ *F₃)=−H₃∧F₅. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
open Finset Real
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Gauge.IIBProduct.ThreeForm.Bianchi (scalarWedge)

theorem axion_partialA(χ:X5→ℂ)(x:ProductChart)(i:Idx)(hc:DifferentiableAt ℝ χ x.1):
    partialA (fun y=>χ y.1) x i=partDeriv χ x.1 i:=by
  have Q:=diff_productA χ (fun _=>1) x i hc (differentiableAt_const _)
  simpa using Q
theorem axion_partialS(χ:X5→ℂ)(x:ProductChart)(i:Idx)(hc:DifferentiableAt ℝ χ x.1):
    partialS (fun y=>χ y.1) x i=0:=by
  have Q:=diff_productS χ (fun _=>1) x i hc (differentiableAt_const _)
  simpa [partDeriv] using Q

def axionWedge10(χ:X5→ℂ)(W:Field10)(x:ProductChart)(I J:Slot):ℂ:=
  (∑i∈I,(-1:ℂ)^before I i*partialA (fun y=>χ y.1) x i*W x (I.erase i) J)+
  (∑j∈J,(-1:ℂ)^(I.card+before J j)*partialS (fun y=>χ y.1) x j*W x I (J.erase j))

theorem actual_axion_wedge(χ:X5→ℂ)(H S:Field)(x:ProductChart)(I J:Slot)
    (hc:DifferentiableAt ℝ χ x.1):
    axionWedge10 χ (productField 2 5 H S) x I J=
      productField 3 5 (fun y K=>scalarWedge χ H y K) S x I J:=by
  unfold axionWedge10
  simp only [axion_partialA χ x _ hc,axion_partialS χ x _ hc,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  by_cases h:I.card=3∧J.card=5
  · simp only [productField,h,if_true,scalarWedge,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i hi
    have C:(I.erase i).card=2:=by rw [card_erase_of_mem hi,h.1] <;>norm_num
    simp [C] <;>ring
  · rw [Finset.sum_eq_zero]
    · simp only [productField,h,if_false]
    · intro i hi
      have C:¬((I.erase i).card=2∧J.card=5):=by
        rw [card_erase_of_mem hi]
        rintro ⟨A,B⟩
        exact h ⟨by omega,B⟩
      simp [productField,C]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem actual_magnetic_order_sign:
    ∀I:Slot,I.card=3→RR.shuffle (AdS5CFT4.Protected.KK.ThreeForm.join I ∅) RR.sSet=1:=by decide

def actualMagneticWedge(L:ℝ)(H:Field)(b:X5→ℝ)(x:ProductChart)(I J:Slot):ℂ:=
  if I.card=3∧J.card=5 then
    (RR.shuffle (AdS5CFT4.Protected.KK.ThreeForm.join I ∅) RR.sSet:ℂ)*
      H x.1 I*(4/L:ℝ)*sphereVolume b x.2 J else 0

theorem magnetic_source_split(L:ℝ)(H:Field)(b:X5→ℝ)(x:ProductChart)(I J:Slot):
    actualMagneticWedge L H b x I J=
      productField 3 5 (fun y K=>(4/L:ℝ)*H y K) (sphereVolume b) x I J:=by
  by_cases h:I.card=3∧J.card=5
  · simp only [actualMagneticWedge,productField,h,if_true,actual_magnetic_order_sign I h.1,Int.cast_one,one_mul]
    ring
  · simp only [actualMagneticWedge,productField,h,if_false]

theorem sphere_volume_full (b:X5→ℝ)(y:X5):
    sphereVolume b y Finset.univ=(b y)^5:=by
  simp [sphereVolume,starS,hScale,signS,sort5]

theorem sphere_volume_nonzero {b:X5→ℝ}{y:X5}(hb:0<b y):
    sphereVolume b y Finset.univ≠0:=by
  rw [sphere_volume_full]
  exact_mod_cast pow_ne_zero 5 hb.ne'

#print axioms actual_axion_wedge
#print axioms actual_magnetic_order_sign
#print axioms magnetic_source_split
#print axioms sphere_volume_nonzero
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Hodge
