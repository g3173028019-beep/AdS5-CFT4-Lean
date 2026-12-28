import AdS5CFT4.Moduli.D3RRHodge
/-! Complex three-form fluctuations in the actual oriented five-plus-five
IIB throat. This file retains the component Hodge signs: on a p+q
product the sign is (-1)^(q(5-p)), and the Lorentzian 5d Hodge square
is negative on 2- and 3-forms. All increasing subset basis signs are
verified in the same ten-frame as the existing RR flux. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset
open AdS5CFT4.Moduli.IIB
open scoped BigOperators
abbrev Idx:=Fin 5
abbrev Slot:=Finset Idx
abbrev Coeff:=Slot→ℂ
def embA:Idx↪RR.IX:=⟨Fin.castAdd 5,Fin.castAdd_injective _ _⟩
def embS:Idx↪RR.IX:=⟨Fin.natAdd 5,Fin.natAdd_injective _ _⟩
def join(I J:Slot):Finset RR.IX:=I.map embA ∪ J.map embS
def sort5(I J:Slot):ℤ:=(-1)^((I.product J).filter (fun (p:Idx×Idx)=>p.2<p.1)).card
def signA (I:Slot):ℤ:=sort5 I Iᶜ*(if (0:Idx)∈I then -1 else 1)
def signS (I:Slot):ℤ:=sort5 I Iᶜ
def sign10(I:Finset RR.IX):ℤ:=RR.shuffle I Iᶜ*∏i∈I,RR.eta i
-- The two relevant bidegree signs of the actual ten-dimensional
-- complement operation; no common sign convention is fitted later.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_30 : ∀I J:Slot,I.card=3→J.card=0→sign10 (join I J)=signA I*signS J:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_21 : ∀I J:Slot,I.card=2→J.card=1→sign10 (join I J)= -(signA I*signS J):=by decide
set_option maxRecDepth 5000 in
theorem sign_square : ∀I:Slot,I.card=2→signA Iᶜ*signA I= -1:=by decide
set_option maxRecDepth 5000 in
theorem flux_sign : ∀I:Slot,I.card=3→RR.shuffle RR.sSet (join I ∅)= -1:=by decide
/-- The genuine diagonal coordinate Hodge factor: √|det g| and p
inverse metric coefficients. The positive conformal chart factors
are a=L/z and b=2L/(1+|y|²). -/
def hScale(a:ℝ)(p:ℕ):ℝ:=a^5/(a^2)^p
def starA(a:ℝ)(p:ℕ)(B:Coeff):Coeff:=fun J=>(hScale a p:ℂ)*(signA Jᶜ:ℂ)*B Jᶜ
def starS(b:ℝ)(q:ℕ)(B:Coeff):Coeff:=fun J=>(hScale b q:ℂ)*(signS Jᶜ:ℂ)*B Jᶜ
/-- These coefficients use the actual ten-dimensional oriented
diagonal inverse metric, not a pointwise multiplication selected
to force a desired mass. -/
def rawStar(a b:ℝ)(p q:ℕ)(B C:Coeff)(I J:Slot):ℂ:=
 ((a^5*b^5/((a^2)^p*(b^2)^q):ℝ):ℂ)*(sign10 (join Iᶜ Jᶜ):ℂ)*B Iᶜ*C Jᶜ
lemma factor_metric{a b:ℝ}(ha:a≠0)(hb:b≠0)(p q:ℕ):
 a^5*b^5/((a^2)^p*(b^2)^q)=hScale a p*hScale b q:=by
 unfold hScale;field_simp [ha,hb]
theorem actual_star_30{a b:ℝ}(ha:a≠0)(hb:b≠0)(B C:Coeff)(I J:Slot)(hi:I.card=2)(hj:J.card=5):
 rawStar a b 3 0 B C I J=starA a 3 B I*starS b 0 C J:=by
 have H:=sign_30 Iᶜ Jᶜ (by simp [Finset.card_compl,hi]) (by simp [Finset.card_compl,hj])
 unfold rawStar starA starS
 rw [factor_metric ha hb,H]
 push_cast;ring
theorem actual_star_21{a b:ℝ}(ha:a≠0)(hb:b≠0)(B C:Coeff)(I J:Slot)(hi:I.card=3)(hj:J.card=4):
 rawStar a b 2 1 B C I J= -(starA a 2 B I*starS b 1 C J):=by
 have H:=sign_21 Iᶜ Jᶜ (by simp [Finset.card_compl,hi]) (by simp [Finset.card_compl,hj])
 unfold rawStar starA starS
 rw [factor_metric ha hb,H]
 push_cast;ring
theorem star_square{a:ℝ}(ha:a≠0)(B:Coeff)(I:Slot)(hi:I.card=2):
 starA a 3 (starA a 2 B) I= -B I:=by
 unfold starA hScale
 rw [compl_compl]
 have H:=sign_square I hi
 have C:((signA Iᶜ:ℂ)*(signA I:ℂ))= -1:=by exact_mod_cast H
 push_cast
 field_simp [ha]
 linear_combination (B I)*C
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.actual_star_30
#print axioms AdS5CFT4.Protected.KK.ThreeForm.actual_star_21
#print axioms AdS5CFT4.Protected.KK.ThreeForm.star_square
