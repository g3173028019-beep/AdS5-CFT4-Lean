import AdS5CFT4.Moduli.TenS5ChiralHermitianComplement
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianGram
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
def dSlots(a:Axis):Finset ((Axis×Axis)×Bool):=(good a a).product univ
def dKey(a:Axis)(z:(Axis×Axis)×Bool):ℕ:=if z.2 then code a z.1.1 z.1.2 else 63-code a z.1.1 z.1.2
set_option maxRecDepth 5000 in
lemma actual_dKey_image:∀a:Axis,(dSlots a).image (dKey a)=masks.toFinset:=by intro a;fin_cases a <;>decide
set_option maxRecDepth 5000 in
lemma actual_dKey_card:∀a:Axis,(dSlots a).card=masks.toFinset.card:=by intro a;fin_cases a <;>decide
lemma actual_dKey_inj(a:Axis):Set.InjOn (dKey a) (dSlots a):=by
 apply Finset.card_image_iff.mp
 rw [actual_dKey_image,actual_dKey_card]
set_option maxRecDepth 5000 in
lemma actual_sign_squares:∀a:Axis,∀z:Axis×Axis,z∈good a a→(ordI a z.1 z.2)^2=1 ∧ (hsign a z.1 z.2)^2=1:=by intro a;fin_cases a <;>decide
lemma actual_magSet(A:AData):(∑m∈masks.toFinset,(A m)^2)=mag2 A:=by
 unfold mag2;exact List.sum_toFinset _ (by decide:masks.Nodup)
lemma actual_gram_diag(A:AData)(a:Axis):gram A a a=mag2 A:=by
 rw [actual_good_sum]
 calc _=∑z∈good a a,((A (code a z.1 z.2))^2+(A (63-code a z.1 z.2))^2):=by
        apply sum_congr rfl;intro z hz
        obtain ⟨O,S⟩:=actual_sign_squares a z hz
        have O':(ordI a z.1 z.2:ℝ)^2=1:=by exact_mod_cast O
        have S':(hsign a z.1 z.2:ℝ)^2=1:=by exact_mod_cast S
        simp_rw [alpha_read,beta_read]
        calc _=(ordI a z.1 z.2:ℝ)^2*(A (code a z.1 z.2))^2+(hsign a z.1 z.2:ℝ)^2*(A (63-code a z.1 z.2))^2:=by ring
             _=_:=by rw [O',S'];ring
      _=∑z∈dSlots a,(A (dKey a z))^2:=by
        have H:(∑z∈dSlots a,(A (dKey a z))^2)=
          ∑z∈good a a,∑t:Bool,(A (dKey a (z,t)))^2:=by
          exact Finset.sum_finset_product (dSlots a) (good a a) (fun _=>(Finset.univ:Finset Bool)) (fun p=>by unfold dSlots;exact Finset.mem_product)
        rw [H]
        apply sum_congr rfl;intro z _
        simp [Fintype.sum_bool,dKey,add_comm]
      _=∑m∈masks.toFinset,(A m)^2:=by rw [←actual_dKey_image a,sum_image (actual_dKey_inj a)]
      _=_:=actual_magSet A
#print axioms actual_dKey_image
#print axioms actual_dKey_card
#print axioms actual_dKey_inj
#print axioms actual_sign_squares
#print axioms actual_gram_diag
end AdS5CFT4.Moduli.ChiralHermitianGram
