import AdS5CFT4.SUSY.D3KSEWarpClifford
import AdS5CFT4.SUSY.RankWallCount
/-! Genuine D3 physical projection on two real positive MW
parameters combined as complex Weyl. The complex iΓ0123
involution and complementary even exchange are actual
Clifford matrices. Preserve 16 real (not 16 complex). -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Dyon RankWall
def swap:M32:=Complex.I • (P 0*N 0)
lemma P0_sq:P 0*P 0= -(1:M32):=by unfold P;rw [g10_sq];norm_num [sig10,wid]
lemma pairPN_sq:(P 0*N 0)*(P 0*N 0)=1:=by
 calc
  _=P 0*(N 0*P 0)*N 0:=by noncomm_ring
  _= -((P 0*P 0)*(N 0*N 0)):=by rw [show N 0*P 0= -(P 0*N 0) by rw [PN_anti,neg_neg]];noncomm_ring
  _=_:=by rw [P0_sq,N_sq,neg_mul,one_mul,neg_neg]
lemma swap_sq:swap*swap= -(1:M32):=by
 unfold swap
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,pairPN_sq,neg_one_smul]
lemma swap_even:evenOp swap:=by
 unfold swap
 apply evenSmul
 unfold evenOp P N
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma gate_swap:gate*swap= -(swap*gate):=by
 unfold swap
 rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,gate_anti,neg_mul,mul_assoc,gate_comm,←mul_assoc,smul_neg]
def gateOp:V16→ₗ[ℝ]V16:=(leftBlock gate).mulVecLin.restrictScalars ℝ
def swapOp:V16→ₗ[ℝ]V16:=(leftBlock swap).mulVecLin.restrictScalars ℝ
lemma gateOp_sq(v:V16):gateOp (gateOp v)=v:=by
 apply left_inj_real
 change left (leftBlock gate*ᵥ (leftBlock gate*ᵥ v))=left v
 rw [←even_apply_left _ gate_even,←even_apply_left _ gate_even,Matrix.mulVec_mulVec,gate_sq,Matrix.one_mulVec]
lemma swapOp_sq(v:V16):swapOp (swapOp v)= -v:=by
 apply left_inj_real
 change left (leftBlock swap*ᵥ (leftBlock swap*ᵥ v))=left (-v)
 rw [←even_apply_left _ swap_even,←even_apply_left _ swap_even,Matrix.mulVec_mulVec,swap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma gateOp_swap(v:V16):gateOp (swapOp v)= -swapOp (gateOp v):=by
 apply left_inj_real
 change left (leftBlock gate*ᵥ (leftBlock swap*ᵥ v))=left (-(leftBlock swap*ᵥ (leftBlock gate*ᵥ v)))
 rw [←even_apply_left _ gate_even,←even_apply_left _ swap_even,Matrix.mulVec_mulVec,gate_swap,
 Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ swap_even,←even_apply_left _ gate_even]
def selected:Submodule ℝ V16:=signSpace gateOp (-1)
theorem actual_16:Module.finrank ℝ selected=16:=by
 have fuel:=half_dimension gateOp swapOp gateOp_sq swapOp_sq gateOp_swap
 rw [real_initial_dim] at fuel
 change Module.finrank ℝ selected+Module.finrank ℝ selected=32 at fuel
 omega
theorem selected_gate(v:V16):v∈selected↔gate*ᵥ left v= -(left v):=by
 unfold selected
 rw [RankWall.neg_mem,even_apply_left _ gate_even,←left_neg]
 constructor
 · intro H;exact congrArg left H
 · intro H;exact left_inj_real H
#print axioms actual_16
#print axioms selected_gate
end AdS5CFT4.SUSY.IIBSpin.WarpD3
