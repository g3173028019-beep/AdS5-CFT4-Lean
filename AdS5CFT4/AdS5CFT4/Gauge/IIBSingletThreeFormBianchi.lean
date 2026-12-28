import AdS5CFT4.Protected.C4MixedBianchi
/-! The real six-form H₃∧F₃ in the genuine 5+5 increasing wedge
basis vanishes when both fields are purely external. This is a
dimension statement, not a consequence of their norm or equations
of motion. Thus the F₅ Bianchi source remains zero even at
nonlinear order in this sector. Modified F₃=dC₂−χH₃ has the
expected external dF₃=H₃∧dχ when dH₃=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm.Bianchi
open Finset
open scoped BigOperators
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff ProductChart Field Field10
  before d5 d10 productField partDeriv smoothAt derivative_A derivative_S derivative_other
  partialA_zero partialS_zero)
abbrev X5:=AdS5CFT4.Protected.KK.ThreeForm.Chart

theorem disjoint_triples_impossible(A B:Slot)(ha:A.card=3)(hb:B.card=3):
    ¬Disjoint A B:=by
  intro h
  have K:=Finset.card_union_of_disjoint h
  have L:=Finset.card_le_univ (A∪B)
  norm_num [ha,hb] at K L
  omega

/-- Genuine increasing-basis wedge coefficient: split the target
set into the ordered first 3 and residual 3 slots, with shuffle
sign. Since there are only 5 external axes, no split survives. -/
def wedgeExternal3(A B:Coeff)(K:Slot):ℂ:=
  ∑U∈K.powerset,if U.card=3∧(K\U).card=3 then
    (AdS5CFT4.Protected.KK.ThreeForm.sort5 U (K\U):ℂ)*A U*B (K\U) else 0

theorem actual_HF_wedge_zero(A B:Coeff)(K:Slot):wedgeExternal3 A B K=0:=by
  unfold wedgeExternal3
  apply Finset.sum_eq_zero
  intro U hU
  have Ksub:U⊆K:=Finset.mem_powerset.mp hU
  have J:¬(U.card=3∧(K\U).card=3):=by
    rintro ⟨h1,h2⟩
    exact disjoint_triples_impossible U (K\U) h1 h2 (Finset.disjoint_sdiff)
  simp [J]

def externalField(p:ℕ)(A:Field):Field10:=productField p 0 A (fun _ _=>1)

theorem constant_sphere_external_d(p:ℕ)(A:Field)(x:ProductChart)
    (I J:Slot)(hA:smoothAt A x.1):
    d10 (externalField p A) x I J=externalField (p+1) (d5 A) x I J:=by
  have C:smoothAt (fun _ _=>1) x.2:=fun _=>differentiableAt_const _
  by_cases h:I.card=p+1 ∧ J.card=0
  · rw [externalField,derivative_A p 0 A _ x I J h.1 h.2 hA C]
    simp [externalField,productField,h]
  by_cases q:I.card=p ∧ J.card=1
  · rw [externalField,derivative_S p 0 A _ x I J q.1 q.2 hA C]
    simp only [externalField,productField,h,if_false]
    simp [d5,partDeriv]
  rw [externalField,derivative_other p 0 A _ x I J ⟨h,q⟩]
  simp only [externalField,productField,h,if_false]

theorem actual_external_potential(B:Field)(x:ProductChart)(I J:Slot)(hB:smoothAt B x.1):
    d10 (externalField 2 B) x I J=externalField 3 (d5 B) x I J:=
  constant_sphere_external_d 2 B x I J hB

def multiplyScalar(χ:X5→ℂ)(H:Field):Field:=fun x I=>χ x*H x I
def scalarWedge(χ:X5→ℂ)(H:Field)(x:X5)(I:Slot):ℂ:=
  ∑i∈I,(-1:ℂ)^(before I i)*partDeriv χ x i*H x (I.erase i)

theorem exterior_scalar_product(χ:X5→ℂ)(H:Field)(x:X5)(I:Slot)
    (hc:DifferentiableAt ℝ χ x)(hH:smoothAt H x):
    d5 (multiplyScalar χ H) x I=scalarWedge χ H x I+χ x*d5 H x I:=by
  unfold d5 scalarWedge multiplyScalar partDeriv
  have D(i:Idx):fderiv ℝ (fun y=>χ y*H y (I.erase i)) x
      (AdS5CFT4.Protected.KK.ThreeForm.basis i)=
      fderiv ℝ χ x (AdS5CFT4.Protected.KK.ThreeForm.basis i)*H x (I.erase i)+
      χ x*fderiv ℝ (fun y=>H y (I.erase i)) x (AdS5CFT4.Protected.KK.ThreeForm.basis i):=by
    have Q:HasFDerivAt (fun y=>χ y*H y (I.erase i)) _ x:=hc.hasFDerivAt.mul (hH (I.erase i)).hasFDerivAt
    rw [Q.fderiv]
    simp
    ring
  simp_rw [D,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1 <;>apply Finset.sum_congr rfl <;>intro i _ <;>ring

def modifiedThree(χ:X5→ℂ)(B C:Field):Field:=fun x I=>d5 C x I-χ x*d5 B x I

theorem actual_modified_three_bianchi(χ:X5→ℂ)(B C:Field)(x:X5)(I:Slot)
    (hc:DifferentiableAt ℝ χ x)
    (hB:AdS5CFT4.Protected.KK.C4.smooth2 B x)(hC:AdS5CFT4.Protected.KK.C4.smooth2 C x):
    d5 (modifiedThree χ B C) x I= -scalarWedge χ (d5 B) x I:=by
  have HB:=AdS5CFT4.Protected.KK.C4.d5_smooth B x hB
  have HC:=AdS5CFT4.Protected.KK.C4.d5_smooth C x hC
  have Q:d5 (modifiedThree χ B C) x I=
      d5 (d5 C) x I-d5 (multiplyScalar χ (d5 B)) x I:=by
    change (∑i∈I,(-1:ℂ)^before I i*fderiv ℝ
      (fun y=>d5 C y (I.erase i)-χ y*d5 B y (I.erase i)) x
        (AdS5CFT4.Protected.KK.ThreeForm.basis i))=
      (∑i∈I,(-1:ℂ)^before I i*fderiv ℝ
        (fun y=>d5 C y (I.erase i)) x (AdS5CFT4.Protected.KK.ThreeForm.basis i))-
      (∑i∈I,(-1:ℂ)^before I i*fderiv ℝ
        (fun y=>χ y*d5 B y (I.erase i)) x (AdS5CFT4.Protected.KK.ThreeForm.basis i))
    have E(i:Idx):DifferentiableAt ℝ (fun y=>χ y*d5 B y (I.erase i)) x:=hc.mul (HB _)
    have D(i:Idx): fderiv ℝ (fun y=>d5 C y (I.erase i)-χ y*d5 B y (I.erase i)) x
        (AdS5CFT4.Protected.KK.ThreeForm.basis i)=
      fderiv ℝ (fun y=>d5 C y (I.erase i)) x (AdS5CFT4.Protected.KK.ThreeForm.basis i)-
      fderiv ℝ (fun y=>χ y*d5 B y (I.erase i)) x (AdS5CFT4.Protected.KK.ThreeForm.basis i):=by
      rw [fderiv_fun_sub (HC (I.erase i)) (E i)] <;>rfl
    simp_rw [D,mul_sub,Finset.sum_sub_distrib]
  rw [Q,exterior_scalar_product χ (d5 B) x I hc HB,
    AdS5CFT4.Protected.KK.C4.original_d5_squared_zero C x I hC,
    AdS5CFT4.Protected.KK.C4.original_d5_squared_zero B x I hB]
  ring

#print axioms actual_HF_wedge_zero
#print axioms actual_external_potential
#print axioms exterior_scalar_product
#print axioms actual_modified_three_bianchi
end AdS5CFT4.Gauge.IIBProduct.ThreeForm.Bianchi
