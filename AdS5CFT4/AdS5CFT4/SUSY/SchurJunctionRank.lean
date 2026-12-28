import AdS5CFT4.SUSY.SchurJunctionClifford
/-! Exact quarter-BPS count in the genuine real seed space for the
nonparallel coplanar classical probe projections. The second
condition Kf=if cuts the true F1-fixed real space in half,
using an explicit exchange of eigenspaces by the radial gamma. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def junctionA(v:V16):V16:=(-Complex.I) • (junctionK *ᵥ v)
lemma junctionA_twice(v:V16):junctionA (junctionA v)=v:=by
 unfold junctionA
 rw [Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec,junction_K_square,Matrix.neg_mulVec,
  Matrix.one_mulVec,show -Complex.I * -Complex.I=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],neg_one_smul,neg_neg]
lemma junctionA_Q(v:V16):f1Q (junctionA v)=junctionA (f1Q v):=by
 rw [junctionA,Q_complex_smul,junction_QK_anti,show star (-Complex.I)=Complex.I by simp,smul_neg,←neg_smul,junctionA]
lemma junctionA_R(v:V16):junctionA (aK rGamma *ᵥ v)= -(aK rGamma *ᵥ junctionA v):=by
 unfold junctionA
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,junction_RK_anti,Matrix.neg_mulVec,smul_neg,neg_neg]
lemma junctionA_condition(v:V16):junctionA v=v↔junctionK *ᵥ v=Complex.I • v:=by
 constructor
 · intro H
   have E:=congrArg (fun w:V16=>Complex.I • w) H
   unfold junctionA at E
   rw [smul_smul,show Complex.I * -Complex.I=1 by rw [mul_neg,Complex.I_mul_I,neg_neg],one_smul] at E
   exact E
 · intro H
   rw [junctionA,H,smul_smul,show -Complex.I * Complex.I=1 by rw [neg_mul,Complex.I_mul_I,neg_neg],one_smul]

def jointA:f1Fixed→ₗ[ℝ]f1Fixed where
 toFun v:=⟨junctionA v.val,by change f1Q (junctionA v.val)=_;rw [junctionA_Q,show f1Q v.val=v.val from v.property]⟩
 map_add':=by
  intro u v;apply Subtype.ext
  change junctionA (u.val+v.val)=junctionA u.val+junctionA v.val
  rw [junctionA,Matrix.mulVec_add,smul_add,junctionA,junctionA]
 map_smul':=by
  intro r v;apply Subtype.ext
  change junctionA (r • v.val)=r • junctionA v.val
  rw [junctionA,Matrix.mulVec_smul,smul_comm,junctionA]
def jointR:f1Fixed→ₗ[ℝ]f1Fixed where
 toFun v:=⟨aK rGamma *ᵥ v.val,by change f1Q (aK rGamma *ᵥ v.val)=_;rw [Q_radial,show f1Q v.val=v.val from v.property]⟩
 map_add':=by
  intro u v;apply Subtype.ext
  change aK rGamma *ᵥ (u.val+v.val)=aK rGamma *ᵥ u.val+aK rGamma *ᵥ v.val
  exact Matrix.mulVec_add _ _ _
 map_smul':=by
  intro r v;apply Subtype.ext
  change aK rGamma *ᵥ (r • v.val)=r • (aK rGamma *ᵥ v.val)
  exact Matrix.mulVec_smul _ _ _
lemma jointA_twice(v:f1Fixed):jointA (jointA v)=v:=by
 apply Subtype.ext;exact junctionA_twice _
lemma jointR_twice(v:f1Fixed):jointR (jointR v)=v:=by
 apply Subtype.ext
 change aK rGamma *ᵥ (aK rGamma *ᵥ v.val)=v.val
 rw [Matrix.mulVec_mulVec,aK_mul,r_square,aK_one,Matrix.one_mulVec]
lemma jointAR(v:f1Fixed):jointA (jointR v)= -jointR (jointA v):=by
 apply Subtype.ext;exact junctionA_R _

def jointFixed:Submodule ℝ f1Fixed:=LinearMap.ker (jointA-LinearMap.id)
lemma jointFixed_condition(v:f1Fixed):v∈jointFixed↔jointA v=v:=by
 change jointA v-v=0↔_
 exact sub_eq_zero
lemma jointFixed_physical(v:f1Fixed):v∈jointFixed↔junctionK *ᵥ v.val=Complex.I • v.val:=by
 rw [jointFixed_condition,←junctionA_condition]
 exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
def jointPlus(v:f1Fixed):f1Fixed:=(1/2:ℝ) • (v+jointA v)
def jointMinus(v:f1Fixed):f1Fixed:=(1/2:ℝ) • (v-jointA v)
lemma joint_pm(v:f1Fixed):jointPlus v+jointMinus v=v:=by unfold jointPlus jointMinus;module
lemma jointP_eig(v:f1Fixed):jointA (jointPlus v)=jointPlus v:=by
 rw [jointPlus,map_smul,map_add,jointA_twice,add_comm]
lemma jointM_eig(v:f1Fixed):jointA (jointMinus v)= -jointMinus v:=by
 rw [jointMinus,map_smul,map_sub,jointA_twice];module
lemma jointPlus_fixed(v:jointFixed):jointPlus v.val=v.val:=by
 rw [jointPlus,(jointFixed_condition _).mp v.property];module
lemma jointMinus_fixed(v:jointFixed):jointMinus v.val=0:=by
 rw [jointMinus,(jointFixed_condition _).mp v.property,sub_self,smul_zero]
lemma jointPlus_Rfixed(v:jointFixed):jointPlus (jointR v.val)=0:=by
 rw [jointPlus,jointAR,(jointFixed_condition _).mp v.property,add_neg_cancel,smul_zero]
lemma jointMinus_Rfixed(v:jointFixed):jointMinus (jointR v.val)=jointR v.val:=by
 rw [jointMinus,jointAR,(jointFixed_condition _).mp v.property];module
lemma jointPlus_add(u v:f1Fixed):jointPlus (u+v)=jointPlus u+jointPlus v:=by unfold jointPlus;rw [map_add];module
lemma jointMinus_add(u v:f1Fixed):jointMinus (u+v)=jointMinus u+jointMinus v:=by unfold jointMinus;rw [map_add];module
lemma jointPlus_smul(r:ℝ)(v:f1Fixed):jointPlus (r • v)=r • jointPlus v:=by unfold jointPlus;rw [map_smul];module
lemma jointMinus_smul(r:ℝ)(v:f1Fixed):jointMinus (r • v)=r • jointMinus v:=by unfold jointMinus;rw [map_smul];module
def jointSplit(v:f1Fixed):jointFixed×jointFixed:=
 (⟨jointPlus v,(jointFixed_condition _).mpr (jointP_eig v)⟩,
  ⟨jointR (jointMinus v),(jointFixed_condition _).mpr (by rw [jointAR,jointM_eig,map_neg,neg_neg])⟩)
def jointJoin(p:jointFixed×jointFixed):f1Fixed:=p.1.val+jointR p.2.val
def jointEquiv:f1Fixed≃ₗ[ℝ](jointFixed×jointFixed) where
 toFun:=jointSplit
 invFun:=jointJoin
 left_inv:=by intro v;change jointPlus v+jointR (jointR (jointMinus v))=v;rw [jointR_twice,joint_pm]
 right_inv:=by
  intro p;apply Prod.ext
  · apply Subtype.ext
    change jointPlus (p.1.val+jointR p.2.val)=p.1.val
    rw [jointPlus_add,jointPlus_fixed,jointPlus_Rfixed,add_zero]
  · apply Subtype.ext
    change jointR (jointMinus (p.1.val+jointR p.2.val))=p.2.val
    rw [jointMinus_add,jointMinus_fixed,jointMinus_Rfixed,zero_add,jointR_twice]
 map_add':=by
  intro u v;apply Prod.ext
  · apply Subtype.ext;exact jointPlus_add u v
  · apply Subtype.ext;change jointR (jointMinus (u+v))=jointR (jointMinus u)+jointR (jointMinus v)
    rw [jointMinus_add,map_add]
 map_smul':=by
  intro r v;apply Prod.ext
  · apply Subtype.ext;exact jointPlus_smul r v
  · apply Subtype.ext;change jointR (jointMinus (r • v))=r • jointR (jointMinus v)
    rw [jointMinus_smul,map_smul]

theorem joint_real_dim:Module.finrank ℝ jointFixed=8:=by
 letI : Module.Free ℝ jointFixed := Module.Free.of_divisionRing ℝ jointFixed
 have H:=LinearEquiv.finrank_eq jointEquiv
 rw [F1_fixed_dim,Module.finrank_prod] at H
 omega
#print axioms jointFixed_physical
#print axioms joint_real_dim
end AdS5CFT4.SUSY.IIBSpin
