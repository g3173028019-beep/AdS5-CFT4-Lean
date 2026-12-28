import AdS5CFT4.Protected.IIBMixedKillingJets
/-! A genuine nonzero selected charged coexact one-form family:
the scalar null-power in the (X₁,X₂) plane multiplies the
independent ambient Killing one-form rotating (X₃,X₄).
Their planes are orthogonal, which is essential to the actual
co-closedness and Laplacian computation. n+1 is the positive
extra scalar power; n=0 uncharged Killing was checked separately. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
open Finset Complex
open AdS5CFT4.Moduli.IIB.RR
open scoped BigOperators
def rotK(j i:Idx):ℂ:=if j=3∧i=2 then 1 else if j=2∧i=3 then -1 else 0
def rot(j:Idx)(y:Chart):ℂ:=rotK j 2*zc 2 y+rotK j 3*zc 3 y
lemma rot_swap(i j:Idx):rotK i j= -rotK j i:=by fin_cases i <;>fin_cases j <;>norm_num [rotK]
lemma rot_diag(i:Idx):rotK i i=0:=by fin_cases i <;>norm_num [rotK]
lemma rot_smooth(j:Idx)(y:Chart):DifferentiableAt ℝ (rot j) y:=
 ((smooth_zc 2 y).const_mul _).add ((smooth_zc 3 y).const_mul _)
lemma pd_rot(j i:Idx)(y:Chart):partDeriv (rot j) y i=rotK j i:=by
 unfold rot
 rw [pd_add _ _ _ _ ((smooth_zc 2 y).const_mul _) ((smooth_zc 3 y).const_mul _),
   pd_const _ _ _ _ (smooth_zc 2 y),pd_const _ _ _ _ (smooth_zc 3 y),pd_zc,pd_zc]
 fin_cases i <;>norm_num [rotK]
lemma rot_coord(j:Idx)(y:Chart):(∑i:Idx,zc i y*rotK j i)=rot j y:=by
 fin_cases j <;>norm_num [rot,rotK,Fin.sum_univ_five] <;>ring
lemma rot_pol(j:Idx):(∑i:Idx,pol i*rotK j i)=0:=by fin_cases j <;>norm_num [pol,rotK,Fin.sum_univ_five]
lemma rot_tangent(y:Chart):(∑i:Idx,zc i y*rot i y)=0:=by norm_num [rot,rotK,Fin.sum_univ_five];ring
lemma rot_orthogonal(y:Chart):(∑i:Idx,pol i*rot i y)=0:=by norm_num [pol,rot,rotK,Fin.sum_univ_five]
def cov(n:ℕ)(i:Idx)(y:Chart):ℂ:=4*term (n+1) (n+3) y*rot i y
lemma cov_smooth(n:ℕ)(i:Idx)(y:Chart):DifferentiableAt ℝ (cov n i) y:=
 ((smooth_term (n+1) (n+3) y).const_mul _).mul (rot_smooth i y)
lemma pd_cov(n:ℕ)(j i:Idx)(y:Chart):
 partDeriv (cov n j) y i=4*term (n+1) (n+3) y*rotK j i+
 4*((n:ℂ)+1)*term n (n+3) y*pol i*rot j y-
 8*((n:ℂ)+3)*term (n+1) (n+4) y*zc i y*rot j y:=by
 unfold cov
 rw [pd_mul _ _ _ _ ((smooth_term _ _ y).const_mul _) (rot_smooth j y),pd_rot,pd_const _ _ _ _ (smooth_term _ _ y),actual_term_derivative]
 simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_one_sub_one]
 rw [show n+3+1=n+4 by omega]
 ring
def chargedOmega(n:ℕ):Field:=fun y I=>if I.card=1 then cov n (slotIndex I) y else 0
lemma omega_read(n:ℕ)(i:Idx)(y:Chart):chargedOmega n y {i}=cov n i y:=by simp [chargedOmega,singleton_index]
lemma omega_smooth(n:ℕ)(y:Chart):smoothAt (chargedOmega n) y:=by
 intro I;by_cases H:I.card=1 <;>simp [chargedOmega,H,cov_smooth]
def polCross(i j:Idx)(y:Chart):ℂ:=pol i*rot j y-pol j*rot i y
def coordCross(i j:Idx)(y:Chart):ℂ:=zc i y*rot j y-zc j y*rot i y
def curl(n:ℕ)(i j:Idx)(y:Chart):ℂ:=
 8*term (n+1) (n+3) y*rotK j i+
 4*((n:ℂ)+1)*term n (n+3) y*polCross i j y-
 8*((n:ℂ)+3)*term (n+1) (n+4) y*coordCross i j y
lemma curl_swap(n:ℕ)(i j:Idx)(y:Chart):curl n j i y= -curl n i j y:=by unfold curl polCross coordCross;rw [rot_swap i j];ring
lemma curl_diag(n:ℕ)(i:Idx)(y:Chart):curl n i i y=0:=by simp [curl,rot_diag,polCross,coordCross]
lemma omega_pd(n:ℕ)(i j:Idx)(y:Chart):partDeriv (fun z=>chargedOmega n z {j}) y i=partDeriv (cov n j) y i:=by
 rw [show (fun z=>chargedOmega n z {j})=cov n j by funext z;exact omega_read n j z]
theorem original_curl(n:ℕ)(y:Chart)(i j:Idx)(h:i < j):d5 (chargedOmega n) y {i,j}=curl n i j y:=by
 have N:i≠j:=ne_of_lt h
 unfold d5
 rw [sum_insert (by simp [N]),sum_singleton]
 have E:({i,j}:Slot).erase i={j}:=by simp [N]
 have F:({i,j}:Slot).erase j={i}:=by ext k;simp [N,Ne.symm N];aesop
 have R:before ({i,j}:Slot) i=0:=by simp [before,Finset.filter_insert,Finset.filter_singleton,not_lt_of_ge (le_of_lt h)]
 have S:before ({i,j}:Slot) j=1:=by simp [before,Finset.filter_insert,Finset.filter_singleton,h]
 rw [E,F,R,S,omega_pd,omega_pd,pd_cov,pd_cov]
 unfold curl polCross coordCross
 rw [rot_swap i j]
 ring
/-- Literal pullback of the independent rotated ambient covector,
times the original null homogeneous sphere harmonic. -/
def stereoRot(y:Chart)(i:Idx):ℂ:=(stereo y).2 2*(sVel y (coordE i)).2 3-(stereo y).2 3*(sVel y (coordE i)).2 2
theorem actual_charged_pullback(n:ℕ)(y:Chart)(i:Idx):
 selectedY (n+1) y*stereoRot y i=cov n i y:=by
 have E:stereoRot y i=4*invPower 2 y*rot i y:=by
   unfold stereoRot stereo sVel invPower rot
   rw [den_real]
   have D:den y=1+∑j:Idx,y j^2:=by unfold den δdot;simp [pow_two]
   rw [←D]
   unfold zc
   simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
   push_cast
   fin_cases i <;>norm_num [coordE,rotK] <;>field_simp [(den_pos y).ne'] <;>ring
 rw [E]
 unfold cov selectedY term invPower
 rw [show n+3=(n+1)+2 by omega,pow_add]
 ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.original_curl
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.actual_charged_pullback
