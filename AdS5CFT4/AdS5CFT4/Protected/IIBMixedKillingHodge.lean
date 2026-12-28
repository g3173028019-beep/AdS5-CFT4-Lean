import AdS5CFT4.Protected.IIBMixedKillingDivergence
/-! Actual increasing-slot exterior equations of the selected S5
Killing mode. No independent angular mass-eigenvalue assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open scoped BigOperators
lemma angular_one_star{L:ℝ}(hL:0<L)(y:Chart)(i:Idx):
 starFieldS L 1 omega y (univ.erase i)=(signS ({i}:Slot):ℂ)*weightedOmega L i y:=by
 unfold starFieldS starS hScale
 rw [singleton_complement,omega_singleton,←weightedOmega_original]
 have E:(sScale L y)^5/((sScale L y)^2)^1=(sScale L y)^3:=by field_simp [(positive_s hL y).ne']
 rw [E];ring
theorem angular_coclosed{L:ℝ}(hL:0<L)(y:Chart):
 d5 (starFieldS L 1 omega) y univ=0:=by
 unfold d5
 have E(i:Idx):(fun z=>starFieldS L 1 omega z (univ.erase i))=
    (fun z=>(signS ({i}:Slot):ℂ)*weightedOmega L i z):=by funext z;apply angular_one_star hL
 calc
  _=∑i:Idx,partDeriv (weightedOmega L i) y i:=by
   apply sum_congr rfl;intro i hi
   rw [E,pd_const _ _ _ _ (weightedOmega_smooth L i y),←mul_assoc,(singleton_sign i).1]
   have S:(-1:ℂ)^i.val*(signS ({i}:Slot):ℂ)=1:=by
     rw [(singleton_sign i).2];push_cast;fin_cases i <;>norm_num
   rw [S,one_mul]
  _=0:=omega_divergence L y
set_option maxRecDepth 6000 in
lemma pair_complement:∀i j:Idx,i≠j→((univ.erase j:Slot).erase i)ᶜ={i,j}:=by decide +kernel
lemma curl_any_pair(y:Chart)(i j:Idx)(h:i≠j):
 d5 omega y {i,j}=(if i<j then 1 else -1)*curlCoeff i j y:=by
 by_cases E:i<j
 · rw [if_pos E,killed_curl y i j E,one_mul]
 · have K : j < i :=lt_of_le_of_ne (le_of_not_gt E) (Ne.symm h)
   rw [if_neg E,show ({i,j}:Slot)={j,i} by ext k;simp [or_comm],killed_curl y j i K,curl_swap]
   ring
lemma angular_two_star{L:ℝ}(hL:0<L)(y:Chart)(i j:Idx)(h:i≠j):
 starFieldS L 2 (d5 omega) y ((univ.erase j:Slot).erase i)=
 (signS ({i,j}:Slot):ℂ)*(if i<j then 1 else -1)*weightedCurl L i j y:=by
 unfold starFieldS starS hScale
 rw [pair_complement i j h,curl_any_pair y i j h,←weightedCurl_original]
 have E:(sScale L y)^5/((sScale L y)^2)^2=(sScale L y):=by field_simp [(positive_s hL y).ne']
 rw [E];ring
lemma curl_orientation:∀i j:Idx,i≠j→
 (-1:ℤ)^before ((univ:Slot).erase j) i*signS ({i,j}:Slot)*(if i<j then 1 else -1)=-signS ({j}:Slot):=by decide
lemma curl_orientation_C(i j:Idx)(h:i≠j):
 (-1:ℂ)^before ((univ:Slot).erase j) i*(signS ({i,j}:Slot):ℂ)*(if i<j then 1 else -1)= -(signS ({j}:Slot):ℂ):=by
 exact_mod_cast curl_orientation i j h
lemma weightedCurl_diag(L:ℝ)(i:Idx)(y:Chart):weightedCurl L i i y=0:=by simp [←weightedCurl_original,curl_diag]
lemma diag_derivative(L:ℝ)(i:Idx)(y:Chart):partDeriv (weightedCurl L i i) y i=0:=by
 rw [show weightedCurl L i i=fun _=>0 by funext y;exact weightedCurl_diag L i y]
 simp [partDeriv]
/-- The genuine coexact one-form eigenvalue in the radius-L chart. -/
theorem angular_mass_row{L:ℝ}(hL:0<L)(y:Chart)(j:Idx):
 d5 (starFieldS L 2 (d5 omega)) y (univ.erase j)=
 (8/(L:ℂ)^2)*starFieldS L 1 omega y (univ.erase j):=by
 unfold d5
 calc
  _=∑i∈(univ:Slot).erase j, -(signS ({j}:Slot):ℂ)*partDeriv (weightedCurl L i j) y i:=by
   apply sum_congr rfl
   intro i hi
   have N:i≠j:=(mem_erase.mp hi).1
   have E:(fun z=>starFieldS L 2 (d5 omega) z (((univ:Slot).erase j).erase i))=
      fun z=>(signS ({i,j}:Slot):ℂ)*(if i<j then 1 else -1)*weightedCurl L i j z:=by funext z;apply angular_two_star hL _ _ _ N
   change (-1:ℂ)^before (univ.erase j) i*partDeriv (fun z=>starFieldS L 2 (d5 omega) z ((univ.erase j:Slot).erase i)) y i=_
   rw [E,pd_const _ _ _ _ (weightedCurl_smooth L i j y),←mul_assoc,←mul_assoc,curl_orientation_C i j N]
  _= -(signS ({j}:Slot):ℂ)*(∑i:Idx,partDeriv (weightedCurl L i j) y i):=by
   rw [←mul_sum]
   have H:=sum_erase_add (univ:Slot) (fun i=>partDeriv (weightedCurl L i j) y i) (mem_univ j)
   rw [diag_derivative,add_zero] at H
   rw [H]
  _=_:=by
   have H:=original_curl_divergence hL j y
   simp_rw [weightedCurl_original] at H
   rw [H,angular_one_star hL]
   ring
set_option maxRecDepth 6000 in
lemma all_four_slots:∀I:Slot,I.card=4→∃j:Idx,I=univ.erase j:=by decide +kernel
theorem angular_mass{L:ℝ}(hL:0<L)(y:Chart)(I:Slot)(hI:I.card=4):
 d5 (starFieldS L 2 (d5 omega)) y I=(8/(L:ℂ)^2)*starFieldS L 1 omega y I:=by
 obtain ⟨j,rfl⟩:=all_four_slots I hI
 exact angular_mass_row hL y j
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.angular_coclosed
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.angular_mass
