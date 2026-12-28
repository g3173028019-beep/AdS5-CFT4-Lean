import AdS5CFT4.SUSY.ClassicalSYMReduction
/-! Actual original finite-colour bosonic SYM variation under
a selected two-plane SO(6) R rotation, any two distinct scalar
labels. All curvature terms are kept; the quartic and mixed
scalar terms cancel by the actual antisymmetric rotation of
tensor slots. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open AdS5CFT4.Gauge
variable {R:Type*}[CommRing R]{N:ℕ}

def rot{X:Type*}[AddCommGroup X](a b:ScalarLabel)(C:Label→X)(i:Label):X:=
 if i=.inr a then C (.inr b) else if i=.inr b then -C (.inr a) else 0
lemma rot_neg{X:Type*}[AddCommGroup X](a b:ScalarLabel)(C:Label→X)(i:Label):
 rot a b (fun j=> -C j) i= -rot a b C i:=by
 unfold rot;split_ifs <;>simp
lemma coupled_rot(p:Chart R)(C B:Bosons N R)(a b:ScalarLabel)(i j:Label):
 coupled p C i (rot a b B j)=rot a b (fun l=>coupled p C i (B l)) j:=by
 unfold rot
 split_ifs
 · rfl
 · exact coupled_neg p C i _
 · exact (coupledAdd p C i).map_zero
lemma tensor_internal_right(p:Chart R)(C:Bosons N R)(i:Label)(a:ScalarLabel):
 tensor p C i (.inr a)=coupled p C i (C (.inr a)):=by
 simp [tensor,slotD,coupled]
lemma tensor_rot_right(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(i j:Label):
 rot a b (fun l=>tensor p C i l) j=rot a b (fun l=>coupled p C i (C l)) j:=by
 unfold rot;split_ifs <;>simp [tensor_internal_right]
lemma actual_rot_tangent(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(i j:Label):
 tangentTensor p C (rot a b C) i j=
 rot a b (fun l=>tensor p C l j) i+rot a b (fun l=>tensor p C i l) j:=by
 unfold tangentTensor
 rw [coupled_rot,coupled_rot,←tensor_rot_right,←tensor_rot_right]
 have E:rot a b (fun l=>tensor p C l j) i= -rot a b (fun l=>tensor p C j l) i:=by
  rw [←rot_neg]
  congr 1
  funext l;exact tensor_skew p C j l
 rw [E];abel

lemma weighted_rot_pair_sum(a b:ScalarLabel)(h:a≠b)(w:Label→R)(hw:w (.inr a)=w (.inr b))(F:Bosons N R):
 (∑i:Label,w i*pair (F i) (rot a b F i))=0:=by
 have ne:(Sum.inr a:Label)≠Sum.inr b:=by simpa using h
 have E(i:Label):w i*pair (F i) (rot a b F i)=
   (if i=.inr a then w (.inr a)*pair (F (.inr a)) (F (.inr b)) else 0)+
   (if i=.inr b then -(w (.inr b)*pair (F (.inr b)) (F (.inr a))) else 0):=by
  unfold rot
  by_cases ha:i=.inr a
  · subst i;simp [ne]
  · by_cases hb:i=.inr b
    · subst i;simp [Ne.symm ne,pair]
    · simp [ha,hb,pair]
 simp_rw [E,Finset.sum_add_distrib]
 rw [Finset.sum_ite_eq' _ _ _,Finset.sum_ite_eq' _ _ _]
 simp only [Finset.mem_univ,ite_true]
 rw [hw,pair_symm (F (.inr a)) (F (.inr b)),add_neg_cancel]

theorem actual_bosonic_R_variation(p:Chart R)(C:Bosons N R)(k:R)(w:Label→R)(a b:ScalarLabel)
 (h:a≠b)(hw:w (.inr a)=w (.inr b)):
 firstDensity p k w C (rot a b C)=0:=by
 unfold firstDensity
 simp_rw [actual_rot_tangent,pair_add_right,mul_add,Finset.sum_add_distrib]
 have E:(∑i:Label,∑j:Label,w i*w j*pair (tensor p C i j) (rot a b (fun l=>tensor p C l j) i))=0:=by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero;intro j _
  have H:=weighted_rot_pair_sum a b h w hw (fun i=>tensor p C i j)
  calc
   _=w j*(∑i:Label,w i*pair (tensor p C i j) (rot a b (fun l=>tensor p C l j) i)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
   _=0:=by rw [H,mul_zero]
 have J:(∑i:Label,∑j:Label,w i*w j*pair (tensor p C i j) (rot a b (fun l=>tensor p C i l) j))=0:=by
  apply Finset.sum_eq_zero;intro i _
  have H:=weighted_rot_pair_sum a b h w hw (tensor p C i)
  calc
   _=w i*(∑j:Label,w j*pair (tensor p C i j) (rot a b (tensor p C i) j)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
   _=0:=by rw [H,mul_zero]
 rw [E,J,add_zero,mul_zero]

theorem scalar_R_Noether_bulk(p:Chart R)(C:Bosons N R)(k:R)(w:Label→R)(a b:ScalarLabel)
 (h:a≠b)(hw:w (.inr a)=w (.inr b)):
 boundary p k w C (rot a b C)=bulk p k w C (rot a b C):=by
 exact sub_eq_zero.mp ((first_variation p k w C (rot a b C)).symm.trans
   (actual_bosonic_R_variation p C k w a b h hw))
#print axioms actual_rot_tangent
#print axioms actual_bosonic_R_variation
#print axioms scalar_R_Noether_bulk
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
