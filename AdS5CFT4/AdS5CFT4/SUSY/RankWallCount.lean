import AdS5CFT4.SUSY.RankWallChiral
/-! General real linear half-count for an involution with an
invertible anticommuting exchange, used for the genuine MW
rank-jump projector. This proves complementary submodules and
their linear equivalence; avoids copy-pasting a physical
eight-state assumption. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

section Linear
variable {V:Type*}[AddCommGroup V][Module ℝ V]
def signSpace(A:V→ₗ[ℝ]V)(s:ℝ):Submodule ℝ V where
 carrier:={v| A v=s • v}
 zero_mem':=by change A 0=s • 0; simp
 add_mem':=by intro x y hx hy;change A (x+y)=_;rw [map_add,show A x=s • x from hx,show A y=s • y from hy,smul_add]
 smul_mem':=by intro r x hx;change A (r • x)=_;rw [map_smul,show A x=s • x from hx,smul_comm r s]

lemma neg_mem(A:V→ₗ[ℝ]V)(v:V):v∈signSpace A (-1)↔A v= -v:=by
 change A v=(-1:ℝ) • v ↔ _
 rw [neg_one_smul]
lemma pos_mem(A:V→ₗ[ℝ]V)(v:V):v∈signSpace A 1↔A v=v:=by
 change A v=(1:ℝ) • v ↔ _
 rw [one_smul]

theorem complementary(A:V→ₗ[ℝ]V)(hA:∀v,A (A v)=v):
 IsCompl (signSpace A (-1)) (signSpace A 1):=by
 constructor
 · rw [Submodule.disjoint_def]
   intro v hv hw
   have h:=((pos_mem A v).mp hw).symm.trans ((neg_mem A v).mp hv)
   have z:(2:ℝ) • v=0:=by
    simpa [two_smul] using congrArg (fun x:V=>v+x) h
   exact (smul_eq_zero.mp z).resolve_left (by norm_num)
 · rw [codisjoint_iff,eq_top_iff]
   intro v _
   apply Submodule.mem_sup.mpr
   refine ⟨(1/2:ℝ) • (v-A v),?_,(1/2:ℝ) • (v+A v),?_,?_⟩
   · rw [neg_mem,map_smul,map_sub,hA];module
   · rw [pos_mem,map_smul,map_add,hA,add_comm]
   · module

def swapSigns(A S:V→ₗ[ℝ]V)(hS:∀v,S (S v)= -v)(hAS:∀v,A (S v)= -S (A v)):
 signSpace A (-1) ≃ₗ[ℝ] signSpace A 1 where
 toFun v:=⟨S v.val,by rw [pos_mem,hAS,(neg_mem A v.val).mp v.property,map_neg,neg_neg]⟩
 invFun v:=⟨-S v.val,by rw [neg_mem,map_neg,hAS,(pos_mem A v.val).mp v.property,neg_neg]⟩
 left_inv:=by intro v;apply Subtype.ext;change -S (S v.val)=v.val;rw [hS,neg_neg]
 right_inv:=by intro v;apply Subtype.ext;change S (-S v.val)=v.val;rw [map_neg,hS,neg_neg]
 map_add':=by intro a b;apply Subtype.ext;exact S.map_add a.val b.val
 map_smul':=by intro r a;apply Subtype.ext;exact S.map_smul r a.val

theorem half_dimension[FiniteDimensional ℝ V](A S:V→ₗ[ℝ]V)
 (hA:∀v,A (A v)=v)(hS:∀v,S (S v)= -v)(hAS:∀v,A (S v)= -S (A v)):
 Module.finrank ℝ (signSpace A (-1)) + Module.finrank ℝ (signSpace A (-1))=Module.finrank ℝ V:=by
 have E:=LinearEquiv.finrank_eq (swapSigns A S hS hAS)
 have F:=Submodule.finrank_add_eq_of_isCompl (complementary A hA)
 rw [←E] at F
 exact F
end Linear

abbrev WallMinus:=signSpace wallOp (-1)
abbrev WallPlus:=signSpace wallOp 1
theorem wall_minus_dim:Module.finrank ℝ WallMinus=8:=by
 have H:=half_dimension wallOp swapOp wallOp2 swapOp2 wallSwapOp
 rw [MWfixed_real_dim] at H
 change Module.finrank ℝ WallMinus+Module.finrank ℝ WallMinus=16 at H
 omega
theorem wall_plus_dim:Module.finrank ℝ WallPlus=8:=by
 rw [←LinearEquiv.finrank_eq (swapSigns wallOp swapOp swapOp2 wallSwapOp)]
 exact wall_minus_dim
theorem wall_total_dim:Module.finrank ℝ (WallMinus×WallPlus)=16:=by
 letI:Module.Free ℝ WallMinus:=Module.Free.of_divisionRing ℝ WallMinus
 letI:Module.Free ℝ WallPlus:=Module.Free.of_divisionRing ℝ WallPlus
 rw [Module.finrank_prod,wall_minus_dim,wall_plus_dim]
lemma wallMinus_cond(v:MWfixed):v∈WallMinus↔wallH16 *ᵥ v.val= -v.val:=by
 rw [neg_mem];exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
lemma wallPlus_cond(v:MWfixed):v∈WallPlus↔wallH16 *ᵥ v.val=v.val:=by
 rw [pos_mem];exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

#print axioms half_dimension
#print axioms wall_total_dim
end AdS5CFT4.SUSY.IIBSpin.RankWall
