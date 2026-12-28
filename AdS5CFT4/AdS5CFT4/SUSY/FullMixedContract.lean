import AdS5CFT4.SUSY.FullMixedGauge
import AdS5CFT4.SUSY.FullMixedColorCov
/-! Pull each color Gauss insertion through the ordered
four-leg sum with the correct dual index. These are finite
summations of noncommuting operators, with no reordering of
the operator word. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
set_option maxHeartbeats 500000
def contract{K L N:ℕ}(c:Ix N→Ix N→Ix N→Ix N→ℂ)
 (A B P Q:Ix N→Op K L N):Op K L N:=
 ∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,c r s p q • (A r*B s*Q q*P p)
lemma rot_left{K L N:ℕ}(a b:Fin N)(F:Ix N→Op K L N)(U:Op K L N)(i:Ix N):
 rotate a b (fun x=>F x*U) i=rotate a b F i*U:=by
 unfold rotate
 by_cases h:b=i.1 <;>by_cases k:a=i.2 <;>
  apply LinearMap.ext <;> intro w <;> simp [h,k,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
lemma rot_right{K L N:ℕ}(a b:Fin N)(F:Ix N→Op K L N)(U:Op K L N)(i:Ix N):
 rotate a b (fun x=>U*F x) i=U*rotate a b F i:=by
 unfold rotate
 by_cases h:b=i.1 <;>by_cases k:a=i.2 <;>
  apply LinearMap.ext <;> intro w <;> simp [h,k,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
lemma sum_last_r{I V:Type*}[Fintype I][AddCommMonoid V](F:I→I→I→I→V):
 (∑r:I,∑s:I,∑p:I,∑q:I,F r s p q)=∑s:I,∑p:I,∑q:I,∑r:I,F r s p q:=by
 calc
  _=∑s:I,∑r:I,∑p:I,∑q:I,F r s p q:=Finset.sum_comm
  _=∑s:I,∑p:I,∑r:I,∑q:I,F r s p q:=by
   apply Finset.sum_congr rfl;intro _ _;exact Finset.sum_comm
  _=_:=by
   apply Finset.sum_congr rfl;intro _ _
   apply Finset.sum_congr rfl;intro _ _
   exact Finset.sum_comm
lemma sum_last_s{I V:Type*}[Fintype I][AddCommMonoid V](F:I→I→I→I→V):
 (∑r:I,∑s:I,∑p:I,∑q:I,F r s p q)=∑r:I,∑p:I,∑q:I,∑s:I,F r s p q:=by
 apply Finset.sum_congr rfl;intro _ _
 calc
  _=∑p:I,∑s:I,∑q:I, F _ s p q:=Finset.sum_comm
  _=_:=by apply Finset.sum_congr rfl;intro _ _;exact Finset.sum_comm
lemma sum_last_p{I V:Type*}[Fintype I][AddCommMonoid V](F:I→I→I→I→V):
 (∑r:I,∑s:I,∑p:I,∑q:I,F r s p q)=∑r:I,∑s:I,∑q:I,∑p:I,F r s p q:=by
 apply Finset.sum_congr rfl;intro _ _
 apply Finset.sum_congr rfl;intro _ _
 exact Finset.sum_comm
theorem transfer_r{K L N:ℕ}(a b:Fin N)(c:Ix N→Ix N→Ix N→Ix N→ℂ)
 (A B P Q:Ix N→Op K L N):
 contract c (rotate a b A) B P Q=contract (fun r s p q=>rotate b a (fun x=>c x s p q) r) A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_r]
 conv_rhs=>rw [sum_last_r]
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 have T:=rotate_transfer a b (fun r=>c r s p q) (fun r=>A r*B s*Q q*P p)
 simpa only [rot_left] using T
theorem transfer_s{K L N:ℕ}(a b:Fin N)(c:Ix N→Ix N→Ix N→Ix N→ℂ)
 (A B P Q:Ix N→Op K L N):
 contract c A (rotate a b B) P Q=contract (fun r s p q=>rotate b a (fun x=>c r x p q) s) A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_s]
 conv_rhs=>rw [sum_last_s]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 have T:=rotate_transfer a b (fun s=>c r s p q) (fun s=>A r*B s*Q q*P p)
 simpa only [rot_left,rot_right] using T
theorem transfer_p{K L N:ℕ}(a b:Fin N)(c:Ix N→Ix N→Ix N→Ix N→ℂ)
 (A B P Q:Ix N→Op K L N):
 contract c A B (rotate a b P) Q=contract (fun r s p q=>rotate b a (fun x=>c r s x q) p) A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_p]
 conv_rhs=>rw [sum_last_p]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro q _
 have T:=rotate_transfer a b (fun p=>c r s p q) (fun p=>A r*B s*Q q*P p)
 simpa only [rot_right] using T
theorem transfer_q{K L N:ℕ}(a b:Fin N)(c:Ix N→Ix N→Ix N→Ix N→ℂ)
 (A B P Q:Ix N→Op K L N):
 contract c A B P (rotate a b Q)=contract (fun r s p q=>rotate b a (fun x=>c r s p x) q) A B P Q:=by
 unfold contract
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro p _
 have T:=rotate_transfer a b (fun q=>c r s p q) (fun q=>A r*B s*Q q*P p)
 simpa only [rot_left,rot_right] using T
theorem contract_color_cancel{K L N:ℕ}(a b:Fin N)(A B P Q:Ix N→Op K L N):
 contract color (rotate a b A) B P Q+contract color A (rotate a b B) P Q-
 contract color A B (rotate b a P) Q-contract color A B P (rotate b a Q)=0:=by
 rw [transfer_r,transfer_s,transfer_p,transfer_q]
 apply LinearMap.ext;intro x
 simp only [contract,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
  ←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←add_smul,←sub_smul,actual_color_invariant,zero_smul,Finset.sum_const_zero,LinearMap.zero_apply]
#print axioms transfer_r
#print axioms transfer_s
#print axioms transfer_p
#print axioms transfer_q
#print axioms contract_color_cancel
end AdS5CFT4.SUSY.FullMixed
