import AdS5CFT4.Protected.IIBMixedChargedDivergence
import AdS5CFT4.Protected.IIBMixedKillingSupport
/-! The same increasing-slot Hodge orientation from the lowest
selected mode is reused for the charged coexact family. Only the
new angular field coefficients and their actual curls enter. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
open Finset Complex
open scoped BigOperators
lemma one_star{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart)(i:Idx):
 starFieldS L 1 (chargedOmega n) y (univ.erase i)=(signS ({i}:Slot):ℂ)*weightedOmega L n i y:=by
 unfold starFieldS starS hScale
 rw [singleton_complement,omega_read,←weighted_omega_original]
 have E:(sScale L y)^5/((sScale L y)^2)^1=(sScale L y)^3:=by field_simp [(positive_s hL y).ne']
 rw [E];ring
theorem angular_coclosed{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 d5 (starFieldS L 1 (chargedOmega n)) y univ=0:=by
 unfold d5
 calc
  _=∑i:Idx,partDeriv (weightedOmega L n i) y i:=by
   apply sum_congr rfl;intro i hi
   have E:(fun z=>starFieldS L 1 (chargedOmega n) z (univ.erase i))=
     fun z=>(signS ({i}:Slot):ℂ)*weightedOmega L n i z:=by funext z;apply one_star hL
   rw [E,pd_const _ _ _ _ (weightedOmega_smooth L n i y),←mul_assoc,(singleton_sign i).1]
   have S:(-1:ℂ)^i.val*(signS ({i}:Slot):ℂ)=1:=by
     rw [(singleton_sign i).2];push_cast;fin_cases i <;>norm_num
   rw [S,one_mul]
  _=0:=charged_omega_divergence L n y
lemma curl_pair(n:ℕ)(y:Chart)(i j:Idx)(h:i≠j):
 d5 (chargedOmega n) y {i,j}=(if i<j then 1 else -1)*curl n i j y:=by
 by_cases E:i<j
 · rw [if_pos E,original_curl n y i j E,one_mul]
 · have K : j < i :=lt_of_le_of_ne (le_of_not_gt E) (Ne.symm h)
   rw [if_neg E,show ({i,j}:Slot)={j,i} by ext k;simp [or_comm],original_curl n y j i K,curl_swap]
   ring
lemma two_star{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart)(i j:Idx)(h:i≠j):
 starFieldS L 2 (d5 (chargedOmega n)) y ((univ.erase j:Slot).erase i)=
 (signS ({i,j}:Slot):ℂ)*(if i<j then 1 else -1)*weightedCurl L n i j y:=by
 unfold starFieldS starS hScale
 rw [pair_complement i j h,curl_pair n y i j h,←weighted_curl_original]
 have E:(sScale L y)^5/((sScale L y)^2)^2=(sScale L y):=by field_simp [(positive_s hL y).ne']
 rw [E];ring
lemma weightedCurl_diag(L:ℝ)(n:ℕ)(i:Idx)(y:Chart):weightedCurl L n i i y=0:=by simp [←weighted_curl_original,curl_diag]
lemma diag_derivative(L:ℝ)(n:ℕ)(i:Idx)(y:Chart):partDeriv (weightedCurl L n i i) y i=0:=by
 rw [show weightedCurl L n i i=fun _=>0 by funext y;exact weightedCurl_diag L n i y]
 simp [partDeriv]
def chargedMass(L:ℝ)(n:ℕ):ℂ:=((n:ℂ)+3)*((n:ℂ)+5)/(L:ℂ)^2
theorem angular_mass_row{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart)(j:Idx):
 d5 (starFieldS L 2 (d5 (chargedOmega n))) y (univ.erase j)=
 chargedMass L n*starFieldS L 1 (chargedOmega n) y (univ.erase j):=by
 unfold chargedMass
 change (∑i∈(univ:Slot).erase j,(-1:ℂ)^before (univ.erase j) i*
     partDeriv (fun z=>starFieldS L 2 (d5 (chargedOmega n)) z ((univ.erase j:Slot).erase i)) y i)=_
 calc
  _=∑i∈(univ:Slot).erase j, -(signS ({j}:Slot):ℂ)*partDeriv (weightedCurl L n i j) y i:=by
   apply sum_congr rfl;intro i hi
   have N:i≠j:=(mem_erase.mp hi).1
   have E:(fun z=>starFieldS L 2 (d5 (chargedOmega n)) z ((univ.erase j:Slot).erase i))=
      fun z=>(signS ({i,j}:Slot):ℂ)*(if i<j then 1 else -1)*weightedCurl L n i j z:=by funext z;apply two_star hL _ _ _ _ N
   rw [E,pd_const _ _ _ _ (weightedCurl_smooth L n i j y),←mul_assoc,←mul_assoc,curl_orientation_C i j N]
  _= -(signS ({j}:Slot):ℂ)*(∑i:Idx,partDeriv (weightedCurl L n i j) y i):=by
   rw [←mul_sum]
   have H:=sum_erase_add (univ:Slot) (fun i=>partDeriv (weightedCurl L n i j) y i) (mem_univ j)
   rw [diag_derivative,add_zero] at H;rw [H]
  _=_:=by rw [charged_mass_density hL n j y,one_star hL];ring
theorem angular_mass{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart)(I:Slot)(hi:I.card=4):
 d5 (starFieldS L 2 (d5 (chargedOmega n))) y I=
 chargedMass L n*starFieldS L 1 (chargedOmega n) y I:=by
 obtain ⟨j,rfl⟩:=all_four_slots I hi;apply angular_mass_row hL
lemma curl_off_degree(n:ℕ)(y:Chart)(I:Slot)(hI:I.card≠2):d5 (chargedOmega n) y I=0:=by
 unfold d5;apply sum_eq_zero;intro i hi
 have E:(I.erase i).card≠1:=by rw [card_erase_of_mem hi];omega
 have F:(fun z=>chargedOmega n z (I.erase i))=fun _=>0:=by funext z;simp [chargedOmega,E]
 rw [F];simp [partDeriv]
theorem smooth_one{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):smoothAt (starFieldS L 1 (chargedOmega n)) y:=by
 intro J;by_cases H:J.card=4
 · obtain ⟨i,rfl⟩:=all_four_slots J H
   simp_rw [one_star hL]
   exact (weightedOmega_smooth L n i y).const_mul _
 · have E:Jᶜ.card≠1:=by rw [card_compl];simp;omega
   simp [starFieldS,starS,chargedOmega,E]
theorem smooth_two{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):smoothAt (starFieldS L 2 (d5 (chargedOmega n))) y:=by
 intro J;by_cases H:J.card=3
 · obtain ⟨i,j,N,rfl⟩:=all_three_slots J H
   simp_rw [two_star hL n _ i j N]
   exact (weightedCurl_smooth L n i j y).const_mul _
 · have E:Jᶜ.card≠2:=by rw [card_compl];simp;omega
   simp [starFieldS,starS,curl_off_degree n _ _ E]
def testPoint:Chart:=basis 0+basis 2
lemma point_num:numerator testPoint=1:=by norm_num [numerator,testPoint,zc,basis]
lemma point_rot:rot 3 testPoint=1:=by norm_num [rot,rotK,testPoint,zc,basis]
lemma point_num0:numerator (basis 0)=1:=by norm_num [numerator,zc,basis]
lemma point_rot0(j:Idx):rot j (basis 0)=0:=by simp [rot,zc,basis]
theorem nonzero_one{L:ℝ}(hL:0<L)(n:ℕ):
 starFieldS L 1 (chargedOmega n) testPoint (univ.erase 3)≠0:=by
 rw [one_star hL];unfold weightedOmega
 have E:signS ({3}:Slot)=-1:=by decide
 rw [E,point_rot];norm_num
 have N:term (n+1) (n+6) testPoint≠0:=by
   unfold term invPower;rw [point_num,one_pow,one_mul]
   exact pow_ne_zero _ (inv_ne_zero (den_ne _))
 have H:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 exact ⟨hL.ne',N⟩
theorem nonzero_two{L:ℝ}(hL:0<L)(n:ℕ):
 starFieldS L 2 (d5 (chargedOmega n)) (basis 0) ((univ.erase 3:Slot).erase 2)≠0:=by
 rw [two_star hL _ _ 2 3 (by decide)]
 have E:signS ({2,3}:Slot)=1:=by decide
 rw [E];unfold weightedCurl rowK rowP rowX coordCross polCross
 rw [point_rot0 2,point_rot0 3]
 norm_num [rotK]
 have N:term (n+1) (n+4) (basis 0)≠0:=by
   unfold term invPower;rw [point_num0,one_pow,one_mul]
   exact pow_ne_zero _ (inv_ne_zero (den_ne _))
 have H:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 exact ⟨hL.ne',N⟩
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.angular_mass
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.angular_coclosed
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.nonzero_one
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.nonzero_two
