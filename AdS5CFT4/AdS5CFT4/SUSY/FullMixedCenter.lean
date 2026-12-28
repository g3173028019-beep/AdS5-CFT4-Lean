import AdS5CFT4.SUSY.FullMixedContract
import AdS5CFT4.SUSY.SL2FiniteCenter
/-! Genuine SU(N) center projection of the arbitrary mixed
finite-color one-loop source. This uses the exact old matrix
trace selector, not a trace-basis assumption. Any of the four
individual projected legs, even or odd, gives exactly the same
ordered interaction. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators Matrix
open SL2Finite (Ix Mat E PE d br color color_sym dropPeLeft)
lemma color_pair_swap{N:ℕ}(r s p q:Ix N):color r s p q=color s r q p:=by
 unfold color
 exact Matrix.trace_mul_comm _ _
lemma project_slot_p{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(r s q:Ix N)
 (F:Mat N ℂ→ₗ[ℂ] W):
 (∑p:Ix N,color r s p q • F (PE α p))=∑p:Ix N,color r s p q • F (E p):=
 dropPeLeft α (E r) (E s) q F
lemma project_slot_q{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(r s p:Ix N)
 (F:Mat N ℂ→ₗ[ℂ] W):
 (∑q:Ix N,color r s p q • F (PE α q))=∑q:Ix N,color r s p q • F (E q):=by
 simp_rw [show ∀q:Ix N,color r s p q=color s r q p from fun q=>color_pair_swap r s p q]
 exact project_slot_p α s r p F
lemma project_slot_r{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(s p q:Ix N)
 (F:Mat N ℂ→ₗ[ℂ] W):
 (∑r:Ix N,color r s p q • F (PE α r))=∑r:Ix N,color r s p q • F (E r):=by
 simp_rw [show ∀r:Ix N,color r s p q=color p q r s from fun r=>color_sym r s p q]
 exact project_slot_p α p q s F
lemma project_slot_s{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(r p q:Ix N)
 (F:Mat N ℂ→ₗ[ℂ] W):
 (∑s:Ix N,color r s p q • F (PE α s))=∑s:Ix N,color r s p q • F (E s):=by
 simp_rw [show ∀s:Ix N,color r s p q=color s r q p from fun s=>color_pair_swap r s p q]
 exact project_slot_r α r q p F
def modeLinear{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](f:Ix N→W):Mat N ℂ→ₗ[ℂ] W where
 toFun M:=∑p:Ix N,M p.1 p.2 • f p
 map_add' U V:=by simp [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
 map_smul' z U:=by simp [Matrix.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
lemma mode_unit{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](f:Ix N→W)(r:Ix N):
 modeLinear f (E r)=f r:=by
 rcases r with ⟨i,j⟩
 unfold modeLinear
 simp only [LinearMap.coe_mk,AddHom.coe_mk,E,Fintype.sum_prod_type]
 -- The matrix unit picks exactly one actual color coordinate.
 simp [Matrix.single,ite_smul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',and_comm,eq_comm]
def projectedMode{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(f:Ix N→W)(r:Ix N):W:=
 modeLinear f (PE α r)
lemma proj_eq{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(f:Ix N→W)(r:Ix N):
 projectedMode α f r=modeLinear f (PE α r):=rfl
lemma mode_project_read{N:ℕ}{W:Type*}[AddCommGroup W][Module ℂ W](α:ℂ)(f:Ix N→W)(r:Ix N):
 projectedMode α f r=f r-(α*trace (E r:Mat N ℂ)) • modeLinear f 1:=by
 simp only [projectedMode,PE,map_sub,map_smul,mode_unit]
lemma trace_free_unit{N:ℕ}(hN:0<N)(r:Ix N):(PE (1/(N:ℂ)) r:Mat N ℂ).trace=0:=by
 unfold PE
 rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp [H] <;>ring
lemma project_left{K L N:ℕ}(α:ℂ)(F:Ix N→Op K L N)(U:Op K L N)(r:Ix N):
 projectedMode α (fun x=>F x*U) r=projectedMode α F r*U:=by
 unfold projectedMode modeLinear
 apply LinearMap.ext;intro w
 simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,Module.End.mul_apply,LinearMap.smul_apply]
lemma project_right{K L N:ℕ}(α:ℂ)(F:Ix N→Op K L N)(U:Op K L N)(r:Ix N):
 projectedMode α (fun x=>U*F x) r=U*projectedMode α F r:=by
 unfold projectedMode modeLinear
 apply LinearMap.ext;intro w
 simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,Module.End.mul_apply,LinearMap.smul_apply,map_sum,map_smul]
theorem drop_r{K L N:ℕ}(α:ℂ)(A B P Q:Ix N→Op K L N):
 contract color (projectedMode α A) B P Q=contract color A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_r]
 conv_rhs=>rw [sum_last_r]
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 have T:=project_slot_r α s p q (modeLinear (fun r=>A r*B s*Q q*P p))
 simpa only [←proj_eq,mode_unit,project_left] using T
theorem drop_s{K L N:ℕ}(α:ℂ)(A B P Q:Ix N→Op K L N):
 contract color A (projectedMode α B) P Q=contract color A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_s]
 conv_rhs=>rw [sum_last_s]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 have T:=project_slot_s α r p q (modeLinear (fun s=>A r*B s*Q q*P p))
 simpa only [←proj_eq,mode_unit,project_left,project_right] using T
theorem drop_p{K L N:ℕ}(α:ℂ)(A B P Q:Ix N→Op K L N):
 contract color A B (projectedMode α P) Q=contract color A B P Q:=by
 unfold contract
 conv_lhs=>rw [sum_last_p]
 conv_rhs=>rw [sum_last_p]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro q _
 have T:=project_slot_p α r s q (modeLinear (fun p=>A r*B s*Q q*P p))
 simpa only [←proj_eq,mode_unit,project_right] using T
theorem drop_q{K L N:ℕ}(α:ℂ)(A B P Q:Ix N→Op K L N):
 contract color A B P (projectedMode α Q)=contract color A B P Q:=by
 unfold contract
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 apply Finset.sum_congr rfl;intro p _
 have T:=project_slot_q α r s p (modeLinear (fun q=>A r*B s*Q q*P p))
 simpa only [←proj_eq,mode_unit,project_left,project_right] using T
theorem true_center_contract{K L N:ℕ}(α:ℂ)(A B P Q:Ix N→Op K L N):
 contract color (projectedMode α A) (projectedMode α B) (projectedMode α P) (projectedMode α Q)=
 contract color A B P Q:=by
 rw [drop_r,drop_s,drop_p,drop_q]
#print axioms trace_free_unit
#print axioms true_center_contract
end AdS5CFT4.SUSY.FullMixed
