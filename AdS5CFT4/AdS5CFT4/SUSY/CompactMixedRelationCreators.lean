import AdS5CFT4.SUSY.CompactMixedFRelations
/-! The literal mixed F-relation subspace is closed under every
actual scalar or fermion creator, with genuine graded signs.
Thus it really is the creator-ideal relations rather than merely
a fitted subspace of chosen trace words. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma relation_BCBC{N:ℕ}(p q:Color N):comm (BC p) (BC q)=0:=
  comm_zero.mpr (BC_commute p q)
lemma relation_BCFC{N:ℕ}(p q:Color N):comm (BC p) (FC q)=0:=
  comm_zero.mpr (cross_BCFC p q)
lemma relation_FCBC{N:ℕ}(p q:Color N):comm (FC p) (BC q)=0:=
  comm_zero.mpr (cross_BCFC q p).symm
lemma relation_FCFC{N:ℕ}(p q:Color N):anti (FC p) (FC q)=0:=FC_anti p q

theorem actual_BC_Bplus{N:ℕ}(p:Color N)(i j:Fin N):comm (BC p) (Bplus i j)=0:=by
  apply LinearMap.ext;intro v
  simp only [Bplus,comm_sumR,comm_subR,comm_mulR,relation_BCBC,relation_BCFC,
    LinearMap.zero_apply,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,
    Module.End.mul_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]

theorem actual_BC_Fplus{N:ℕ}(p:Color N)(i j:Fin N):comm (BC p) (Fplus i j)=0:=by
  apply LinearMap.ext;intro v
  simp only [Fplus,comm_sumR,comm_mulR,relation_BCFC,
    LinearMap.zero_apply,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,
    map_zero,zero_add,Finset.sum_const_zero]

theorem actual_FC_Bplus{N:ℕ}(p:Color N)(i j:Fin N):anti (FC p) (Bplus i j)=0:=by
  apply LinearMap.ext;intro v
  simp only [Bplus,anti_sumR,anti_subR,anti_mul_first_even (FC p) (BC _),
    anti_mul_first_odd (FC p) (FC _),relation_FCBC,relation_FCFC,
    LinearMap.zero_apply,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,
    Module.End.mul_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]

theorem actual_FC_Fplus{N:ℕ}(p:Color N)(i j:Fin N):comm (FC p) (Fplus i j)=0:=by
  apply LinearMap.ext;intro v
  simp only [Fplus,comm_sumR,comm_mul_odd,relation_FCFC,
    LinearMap.zero_apply,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,
    map_zero,sub_self,Finset.sum_const_zero]

theorem actual_relation_scalar_closed{N:ℕ}(p:Color N){v:Mix N}(h:v∈relationSpan N):
    BC p v∈relationSpan N:=by
  induction h using Submodule.span_induction with
  | mem x hx=>
    rcases hx with ⟨i,j,w,rfl|rfl⟩
    · have K:=LinearMap.congr_fun (comm_zero.mp (actual_BC_Bplus p i j)) w
      change BC p (Bplus i j w)=Bplus i j (BC p w) at K
      rw [K];exact Bplus_relation _ _ _
    · have K:=LinearMap.congr_fun (comm_zero.mp (actual_BC_Fplus p i j)) w
      change BC p (Fplus i j w)=Fplus i j (BC p w) at K
      rw [K];exact Fplus_relation _ _ _
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add];exact (relationSpan N).add_mem ih jh
  | smul z x hx ih=>rw [map_smul];exact (relationSpan N).smul_mem _ ih

theorem actual_relation_fermion_closed{N:ℕ}(p:Color N){v:Mix N}(h:v∈relationSpan N):
    FC p v∈relationSpan N:=by
  induction h using Submodule.span_induction with
  | mem x hx=>
    rcases hx with ⟨i,j,w,rfl|rfl⟩
    · have K:=LinearMap.congr_fun (actual_FC_Bplus p i j) w
      change FC p (Bplus i j w)+Bplus i j (FC p w)=0 at K
      rw [eq_neg_of_add_eq_zero_left K]
      exact (relationSpan N).neg_mem (Bplus_relation _ _ _)
    · have K:=LinearMap.congr_fun (comm_zero.mp (actual_FC_Fplus p i j)) w
      change FC p (Fplus i j w)=Fplus i j (FC p w) at K
      rw [K];exact Fplus_relation _ _ _
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add];exact (relationSpan N).add_mem ih jh
  | smul z x hx ih=>rw [map_smul];exact (relationSpan N).smul_mem _ ih

#print axioms actual_relation_scalar_closed
#print axioms actual_relation_fermion_closed
end AdS5CFT4.SUSY.CompactMixed
