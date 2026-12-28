import AdS5CFT4.SUSY.SchurIIBMajoranaMatrix
import AdS5CFT4.SUSY.SchurIIBKillingInitial
/-! Real-linear charge conjugation on the actual 32-component IIB
spinor, compatible with the literal ten-dimensional Clifford
matrices and positive chiral subspace. The physical two real
Majorana-Weyl spinors are a real structure on the given complex
Weyl variable, not independent newly assumed complex multiplets. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def conjV{I:Type*}(v:I→ℂ):I→ℂ:=fun i=>star (v i)
lemma conjV_invol{I:Type*}(v:I→ℂ):conjV (conjV v)=v:=by ext i;simp [conjV]
lemma conjV_add{I:Type*}(u v:I→ℂ):conjV (u+v)=conjV u+conjV v:=by ext i;simp [conjV]
lemma conjV_smul{I:Type*}(z:ℂ)(v:I→ℂ):conjV (z • v)=star z • conjV v:=by
 ext i;simp [conjV,smul_eq_mul,star_mul,mul_comm]
lemma conjV_mulVec{I J:Type*}[Fintype J](A:Matrix I J ℂ)(v:J→ℂ):
 conjV (A *ᵥ v)=mbar A *ᵥ conjV v:=by
 ext i
 simp [conjV,mbar,Matrix.mulVec,dotProduct,star_sum,star_mul,mul_comm]
def majoranaC(v:V32):V32:=majoranaB *ᵥ conjV v
theorem majoranaC_twice(v:V32):majoranaC (majoranaC v)=v:=by
 unfold majoranaC
 rw [conjV_mulVec,majoranaB_bar,conjV_invol,Matrix.mulVec_mulVec,majoranaB_square,Matrix.one_mulVec]
theorem majoranaC_add(u v:V32):majoranaC (u+v)=majoranaC u+majoranaC v:=by
 rw [majoranaC,conjV_add,Matrix.mulVec_add,majoranaC,majoranaC]
theorem majoranaC_smul(z:ℂ)(v:V32):majoranaC (z • v)=star z • majoranaC v:=by
 unfold majoranaC
 rw [conjV_smul,Matrix.mulVec_smul]
lemma majorana_gamma_move(i:I10):majoranaB*mbar (g10 i)=g10 i*majoranaB:=by
 calc
  _=(majoranaB*mbar (g10 i))*majoranaB*majoranaB:=by
    rw [show (majoranaB*mbar (g10 i))*majoranaB*majoranaB=
     (majoranaB*mbar (g10 i))*(majoranaB*majoranaB) by noncomm_ring,majoranaB_square,mul_one]
  _=_:=by rw [majorana_gamma]
theorem Majorana_Clifford(i:I10)(v:V32):
 majoranaC (g10 i *ᵥ v)=g10 i *ᵥ majoranaC v:=by
 unfold majoranaC
 rw [conjV_mulVec,Matrix.mulVec_mulVec,majorana_gamma_move,←Matrix.mulVec_mulVec]
theorem Majorana_chirality(v:V32):
 majoranaC (chirality *ᵥ v)=chirality *ᵥ majoranaC v:=by
 unfold majoranaC
 rw [conjV_mulVec,chirality_bar,Matrix.mulVec_mulVec,←majorana_chiral,←Matrix.mulVec_mulVec]
lemma positive_chiral_left(v:V32)(h:chirality *ᵥ v=v):
 v=left (fun p=>v (Sum.inl p)):=by
 ext p;rcases p with p|p
 · rfl
 · have E:=congrFun h (Sum.inr p)
   simp [chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,
    left] at E ⊢
   linear_combination -E/2
lemma majorana_left_chiral(v:V16):chirality *ᵥ majoranaC (left v)=majoranaC (left v):=by
 rw [←Majorana_chirality]
 have E:chirality *ᵥ left v=left v:=by
  ext p;rcases p with p|p<;>simp [chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
 rw [E]
def majorana16(v:V16):V16:=fun p=>majoranaC (left v) (Sum.inl p)
theorem majorana_left(v:V16):majoranaC (left v)=left (majorana16 v):=
 positive_chiral_left _ (majorana_left_chiral v)
lemma left_inj_real:Function.Injective left:=by
 intro u v H
 ext i
 exact congrFun H (Sum.inl i)
theorem majorana16_twice(v:V16):majorana16 (majorana16 v)=v:=by
 apply left_inj_real
 rw [←majorana_left,←majorana_left,majoranaC_twice]
theorem majorana16_add(u v:V16):majorana16 (u+v)=majorana16 u+majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,left_add,majoranaC_add,majorana_left,majorana_left,left_add]
theorem majorana16_smul(z:ℂ)(v:V16):majorana16 (z • v)=star z • majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,left_smul,majoranaC_smul,majorana_left,left_smul]
def MWconj:V16→ₗ[ℝ]V16 where
 toFun:=majorana16
 map_add':=majorana16_add
 map_smul':=by
  intro r v
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),majorana16_smul]
  have H:star (r:ℂ)=(r:ℂ):=by simp
  have K:star (algebraMap ℝ ℂ r)=(r:ℂ):=H
  rw [K]
  rfl
#print axioms majoranaC_twice
#print axioms Majorana_Clifford
#print axioms Majorana_chirality
#print axioms majorana16_twice
end AdS5CFT4.SUSY.IIBSpin
