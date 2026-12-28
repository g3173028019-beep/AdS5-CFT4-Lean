import AdS5CFT4.Protected.IIBThreeFormHarmonicEigen
import AdS5CFT4.Moduli.D3FluxChart
/-! Literal stereographic Killing covector for the ambient rotation
of the first two non-projection Cartesian coordinates. This is an
independent angular input for the mixed complex G3 vector, not the
metric/F5 vector equation. The actual pullback and first derivatives
of 4 D⁻²(y₀ dy₁−y₁ dy₀) are proved using real Frechet derivatives. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open AdS5CFT4.Moduli.IIB.RR
open scoped BigOperators
def skew(j i:Idx):ℂ:=if j=1∧i=0 then 1 else if j=0∧i=1 then -1 else 0
def rotation(j:Idx)(y:Chart):ℂ:=skew j 0*zc 0 y+skew j 1*zc 1 y
lemma skew_swap(i j:Idx):skew i j= -skew j i:=by fin_cases i <;>fin_cases j <;>norm_num [skew]
lemma skew_diag(i:Idx):skew i i=0:=by fin_cases i <;>norm_num [skew]
lemma rotation_smooth(j:Idx)(y:Chart):DifferentiableAt ℝ (rotation j) y:=by unfold rotation;exact ((smooth_zc 0 y).const_mul _).add ((smooth_zc 1 y).const_mul _)
lemma pd_rotation(j i:Idx)(y:Chart):partDeriv (rotation j) y i=skew j i:=by
 unfold rotation
 rw [pd_add _ _ _ _ ((smooth_zc 0 y).const_mul _) ((smooth_zc 1 y).const_mul _),pd_const _ _ _ _ (smooth_zc 0 y),pd_const _ _ _ _ (smooth_zc 1 y),pd_zc,pd_zc]
 fin_cases i <;>norm_num [skew]
lemma rotation_dot(j:Idx)(y:Chart):(∑i:Idx,zc i y*skew j i)=rotation j y:=by
 fin_cases j <;>norm_num [rotation,skew,Fin.sum_univ_five] <;>ring
lemma rotation_tangent(y:Chart):(∑i:Idx,zc i y*rotation i y)=0:=by norm_num [rotation,skew,Fin.sum_univ_five];ring
def killed(i:Idx)(y:Chart):ℂ:=4*invPower 2 y*rotation i y
lemma killed_smooth(i:Idx)(y:Chart):DifferentiableAt ℝ (killed i) y:=by unfold killed;exact ((smooth_inv 2 y).const_mul _).mul (rotation_smooth i y)
lemma pd_killed(j i:Idx)(y:Chart):
 partDeriv (killed j) y i=4*invPower 2 y*skew j i-16*zc i y*invPower 3 y*rotation j y:=by
 unfold killed
 rw [pd_mul _ _ _ _ ((smooth_inv 2 y).const_mul _) (rotation_smooth j y),pd_rotation,pd_const _ _ _ _ (smooth_inv 2 y),pd_invPower]
 norm_num;ring
def slotIndex(I:Slot):Idx:=((List.finRange 5).filter (fun i=>i∈I)).getD 0 0
set_option maxRecDepth 6000 in
lemma singleton_index:∀i:Idx,slotIndex {i}=i:=by decide +kernel
def omega:Field:=fun y I=>if I.card=1 then killed (slotIndex I) y else 0
lemma omega_singleton(y:Chart)(i:Idx):omega y {i}=killed i y:=by simp [omega,singleton_index]
lemma omega_smooth(y:Chart):smoothAt omega y:=by
 intro I;by_cases H:I.card=1 <;>simp [omega,H,killed_smooth]
lemma omega_pd(y:Chart)(i j:Idx):partDeriv (fun z=>omega z {j}) y i=partDeriv (killed j) y i:=by
 rw [show (fun z=>omega z {j})=killed j by funext z;exact omega_singleton z j]
def curlCoeff(i j:Idx)(y:Chart):ℂ:=8*invPower 2 y*skew j i-16*invPower 3 y*(zc i y*rotation j y-zc j y*rotation i y)
lemma curl_smooth(i j:Idx)(y:Chart):DifferentiableAt ℝ (curlCoeff i j) y:=by
 unfold curlCoeff
 exact (((smooth_inv 2 y).const_mul _).mul_const _).sub
  (((smooth_inv 3 y).const_mul _).mul (((smooth_zc i y).mul (rotation_smooth j y)).sub ((smooth_zc j y).mul (rotation_smooth i y))))
lemma curl_swap(i j:Idx)(y:Chart):curlCoeff j i y= -curlCoeff i j y:=by unfold curlCoeff;rw [skew_swap i j];ring
lemma curl_diag(i:Idx)(y:Chart):curlCoeff i i y=0:=by simp [curlCoeff,skew_diag]
/-- Original exterior derivative in the increasing-coordinate slot. -/
theorem killed_curl(y:Chart)(i j:Idx)(h:i<j):d5 omega y {i,j}=curlCoeff i j y:=by
 have N:i≠j:=ne_of_lt h
 unfold d5
 rw [sum_insert (by simp [N]),sum_singleton]
 have E:({i,j}:Slot).erase i={j}:=by simp [N]
 have F:({i,j}:Slot).erase j={i}:=by ext k; simp [N,Ne.symm N]; aesop
 have R:before ({i,j}:Slot) i=0:=by simp [before,Finset.filter_insert,Finset.filter_singleton,not_lt_of_ge (le_of_lt h)]
 have S:before ({i,j}:Slot) j=1:=by simp [before,Finset.filter_insert,Finset.filter_singleton,h,N]
 rw [E,F,R,S,omega_pd,omega_pd,pd_killed,pd_killed]
 unfold curlCoeff
 rw [skew_swap i j]
 ring
/-- The actual Cartesian pullback of X₁dX₂−X₂dX₁ from the S5
stereographic curve. The radius-coordinate factor cancels. -/
def stereoCov(y:Chart)(i:Idx):ℂ:=(stereo y).2 0*(sVel y (coordE i)).2 1-(stereo y).2 1*(sVel y (coordE i)).2 0
theorem physical_killing_pullback(y:Chart)(i:Idx):stereoCov y i=killed i y:=by
 unfold stereoCov stereo sVel killed invPower
 rw [den_real]
 have D:den y=1+∑j:Idx,y j^2:=by unfold den δdot;simp [pow_two]
 rw [←D]
 unfold rotation zc
 simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 push_cast
 fin_cases i <;>norm_num [coordE,skew] <;>field_simp [(den_pos y).ne'] <;>ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.killed_curl
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.physical_killing_pullback
