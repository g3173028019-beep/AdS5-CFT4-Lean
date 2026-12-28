import AdS5CFT4.Protected.IIBMixedKillingHodge
/-! The true angular field is supported in the proper bidegree.
The two complementary angular Hodge fields are smooth, and separate
nonzero actual points allow cancellation of each angular factor. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open scoped BigOperators
lemma curl_off_degree(y:Chart)(I:Slot)(hI:I.card≠2):d5 omega y I=0:=by
 unfold d5
 apply sum_eq_zero;intro i hi
 have E:(I.erase i).card≠1:=by rw [card_erase_of_mem hi];omega
 have F:(fun z=>omega z (I.erase i))=fun _=>0:=by funext z;simp [omega,E]
 rw [F];simp [partDeriv]
set_option maxRecDepth 6000 in
lemma all_three_slots:∀J:Slot,J.card=3→∃i j:Idx,i≠j∧J=(univ.erase j).erase i:=by decide +kernel
theorem smooth_angular_one{L:ℝ}(hL:0<L)(y:Chart):smoothAt (starFieldS L 1 omega) y:=by
 intro J;by_cases H:J.card=4
 · obtain ⟨i,rfl⟩:=all_four_slots J H
   simp_rw [angular_one_star hL]
   exact (weightedOmega_smooth L i y).const_mul _
 · have E:Jᶜ.card≠1:=by rw [card_compl];simp;omega
   simp [starFieldS,starS,omega,E]
theorem smooth_angular_two{L:ℝ}(hL:0<L)(y:Chart):smoothAt (starFieldS L 2 (d5 omega)) y:=by
 intro J;by_cases H:J.card=3
 · obtain ⟨i,j,N,rfl⟩:=all_three_slots J H
   simp_rw [angular_two_star hL _ i j N]
   exact (weightedCurl_smooth L i j y).const_mul _
 · have E:Jᶜ.card≠2:=by rw [card_compl];simp;omega
   simp [starFieldS,starS,curl_off_degree _ _ E]
lemma angular_point_one{L:ℝ}(hL:0<L):
 starFieldS L 1 omega (basis 0) (univ.erase 1)≠0:=by
 rw [angular_one_star hL]
 have E:signS ({1}:Slot)=-1:=by decide
 rw [E];unfold weightedOmega invPower rotation
 have D:denominator (basis 0)=2:=by norm_num [denominator,zc,basis,Fin.sum_univ_five]
 rw [D]
 norm_num [skew,zc,basis]
 exact hL.ne'
lemma angular_point_two{L:ℝ}(hL:0<L):
 starFieldS L 2 (d5 omega) 0 ((univ.erase 1:Slot).erase 0)≠0:=by
 rw [angular_two_star hL _ 0 1 (by decide)]
 have E:signS ({0,1}:Slot)=1:=by decide
 rw [E]
 have D:denominator (0:Chart)=1:=by simp [denominator,zc]
 unfold weightedCurl crossed invPower rotation
 rw [D]
 norm_num [skew,zc]
 exact_mod_cast hL.ne'
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.smooth_angular_one
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.smooth_angular_two
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.angular_point_one
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.angular_point_two
