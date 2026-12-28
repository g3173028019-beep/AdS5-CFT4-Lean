import AdS5CFT4.SUSY.PPWaveKSECount
/-! The actual null Γ_+ condition is a real MW half projector.
Its complementary gate exchanges by a genuine spatial
bivector, not an assumed light-cone spinor multiplicity. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon RankWall
def Hproj:M32:=gPair timeId circleId
def Hswap:M32:=gPair circleId (aid 0)
lemma Hproj_sq:Hproj*Hproj=1:=by unfold Hproj;rw [gPair_sq (by decide)];norm_num [sig10]
lemma Hswap_sq:Hswap*Hswap= -(1:M32):=by unfold Hswap;rw [gPair_sq (by decide)];norm_num [sig10,aid]
lemma Hanti:Hproj*Hswap= -(Hswap*Hproj):=by
 unfold Hproj Hswap gPair
 calc
  _=g10 timeId*(g10 circleId*g10 circleId)*g10 (aid 0):=by noncomm_ring
  _=g10 timeId*g10 (aid 0):=by rw [Z_sq,mul_one]
  _=_:=by
   have A:g10 (aid 0)*g10 timeId= -(g10 timeId*g10 (aid 0)):=g10_anti (by decide)
   have C:g10 circleId*g10 (aid 0)= -(g10 (aid 0)*g10 circleId):=g10_anti (by decide)
   have E:(g10 circleId*g10 (aid 0))*(g10 timeId*g10 circleId)= -(g10 timeId*g10 (aid 0)):=by
    calc
     _=g10 circleId*(g10 (aid 0)*g10 timeId)*g10 circleId:=by noncomm_ring
     _= -(g10 circleId*g10 timeId*g10 (aid 0)*g10 circleId):=by rw [A];noncomm_ring
     _=g10 timeId*(g10 circleId*g10 (aid 0))*g10 circleId:=by rw [ZT];noncomm_ring
     _= -(g10 timeId*g10 (aid 0)*(g10 circleId*g10 circleId)):=by rw [C];noncomm_ring
     _=_:=by rw [Z_sq,mul_one]
   rw [E,neg_neg]
lemma pair_even(i j:I10):evenOp (gPair i j):=by
 unfold evenOp gPair
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma pair_real(i j:I10):realOperator (gPair i j):=realOp_mul (Majorana_Clifford _) (Majorana_Clifford _)
lemma TLplus:g10 timeId*Lplus=((Real.sqrt 2:ℂ)⁻¹) • (Hproj-1):=by
 unfold Lplus Hproj gPair
 rw [mul_smul_comm,mul_add,T_sq]
 abel
theorem null_iff_project(v:V32):Lplus*ᵥ v=0↔Hproj*ᵥ v=v:=by
 have E:g10 timeId*ᵥ (Lplus*ᵥ v)=((Real.sqrt 2:ℂ)⁻¹) • (Hproj*ᵥ v-v):=by
  rw [Matrix.mulVec_mulVec,TLplus,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
 constructor
 · intro H
   rw [H,Matrix.mulVec_zero] at E
   have H0:((Real.sqrt 2:ℂ)⁻¹) • (Hproj*ᵥ v-v)=0:=E.symm
   exact sub_eq_zero.mp ((smul_eq_zero.mp H0).resolve_left (inv_ne_zero root_ne))
 · intro H
   rw [H,sub_self,smul_zero] at E
   have A:=congrArg (fun w:V32=>g10 timeId*ᵥ w) E
   rw [Matrix.mulVec_mulVec,T_sq,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero,neg_eq_zero] at A
   exact A
lemma Hproj_even:evenOp Hproj:=pair_even _ _
lemma Hswap_even:evenOp Hswap:=pair_even _ _
def HOp:MWfixed→ₗ[ℝ]MWfixed:=
 realLinear16 (leftBlock Hproj) (even_real_left _ Hproj_even (pair_real _ _))
def HSwapOp:MWfixed→ₗ[ℝ]MWfixed:=
 realLinear16 (leftBlock Hswap) (even_real_left _ Hswap_even (pair_real _ _))
lemma HOp_sq(v:MWfixed):HOp (HOp v)=v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock Hproj*ᵥ (leftBlock Hproj*ᵥ v.val))=left v.val
 rw [←even_apply_left _ Hproj_even,←even_apply_left _ Hproj_even,Matrix.mulVec_mulVec,Hproj_sq,Matrix.one_mulVec]
lemma HSwapOp_sq(v:MWfixed):HSwapOp (HSwapOp v)= -v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock Hswap*ᵥ (leftBlock Hswap*ᵥ v.val))=left (-v.val)
 rw [←even_apply_left _ Hswap_even,←even_apply_left _ Hswap_even,Matrix.mulVec_mulVec,Hswap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma HOp_anti(v:MWfixed):HOp (HSwapOp v)= -HSwapOp (HOp v):=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock Hproj*ᵥ (leftBlock Hswap*ᵥ v.val))=left (-(leftBlock Hswap*ᵥ (leftBlock Hproj*ᵥ v.val)))
 rw [←even_apply_left _ Hproj_even,←even_apply_left _ Hswap_even,Matrix.mulVec_mulVec,
  Hanti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ Hswap_even,←even_apply_left _ Hproj_even]
def nullReal:Submodule ℝ MWfixed:=signSpace HOp 1
theorem nullReal_dim:Module.finrank ℝ nullReal=8:=by
 have H:=half_dimension HOp HSwapOp HOp_sq HSwapOp_sq HOp_anti
 have K:=LinearEquiv.finrank_eq (swapSigns HOp HSwapOp HSwapOp_sq HOp_anti)
 rw [K,MWfixed_real_dim] at H
 change Module.finrank ℝ nullReal+Module.finrank ℝ nullReal=16 at H
 omega
theorem nullReal_iff(v:MWfixed):v∈nullReal↔Lplus*ᵥ left v.val=0:=by
 rw [null_iff_project]
 unfold nullReal
 rw [pos_mem,even_apply_left _ Hproj_even]
 constructor
 · intro H;exact congrArg left (congrArg Subtype.val H)
 · intro H;apply Subtype.ext;exact left_inj_real H
def fullHOp:V16→ₗ[ℝ]V16:=(leftBlock Hproj).mulVecLin.restrictScalars ℝ
def fullHSwap:V16→ₗ[ℝ]V16:=(leftBlock Hswap).mulVecLin.restrictScalars ℝ
lemma fullHOp_sq(v:V16):fullHOp (fullHOp v)=v:=by
 apply left_inj_real
 change left (leftBlock Hproj*ᵥ (leftBlock Hproj*ᵥ v))=left v
 rw [←even_apply_left _ Hproj_even,←even_apply_left _ Hproj_even,Matrix.mulVec_mulVec,Hproj_sq,Matrix.one_mulVec]
lemma fullHSwap_sq(v:V16):fullHSwap (fullHSwap v)= -v:=by
 apply left_inj_real
 change left (leftBlock Hswap*ᵥ (leftBlock Hswap*ᵥ v))=left (-v)
 rw [←even_apply_left _ Hswap_even,←even_apply_left _ Hswap_even,Matrix.mulVec_mulVec,Hswap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma fullH_anti(v:V16):fullHOp (fullHSwap v)= -fullHSwap (fullHOp v):=by
 apply left_inj_real
 change left (leftBlock Hproj*ᵥ (leftBlock Hswap*ᵥ v))=left (-(leftBlock Hswap*ᵥ (leftBlock Hproj*ᵥ v)))
 rw [←even_apply_left _ Hproj_even,←even_apply_left _ Hswap_even,Matrix.mulVec_mulVec,
  Hanti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ Hswap_even,←even_apply_left _ Hproj_even]
def nullFull:Submodule ℝ V16:=signSpace fullHOp 1
theorem nullFull_dim:Module.finrank ℝ nullFull=16:=by
 have H:=half_dimension fullHOp fullHSwap fullHOp_sq fullHSwap_sq fullH_anti
 have K:=LinearEquiv.finrank_eq (swapSigns fullHOp fullHSwap fullHSwap_sq fullH_anti)
 rw [K,real_initial_dim] at H
 change Module.finrank ℝ nullFull+Module.finrank ℝ nullFull=32 at H
 omega
theorem nullFull_iff(v:V16):v∈nullFull↔Lplus*ᵥ left v=0:=by
 rw [null_iff_project]
 unfold nullFull
 rw [pos_mem,even_apply_left _ Hproj_even]
 constructor
 · intro H;exact congrArg left H
 · intro H;exact left_inj_real H
#print axioms null_iff_project
#print axioms nullReal_dim
#print axioms nullReal_iff
#print axioms nullFull_dim
#print axioms nullFull_iff
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
