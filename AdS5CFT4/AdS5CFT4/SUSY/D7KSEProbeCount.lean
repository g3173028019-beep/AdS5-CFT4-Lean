import AdS5CFT4.SUSY.D7KSEProbeGeometry
import AdS5CFT4.SUSY.D3KSEProbeCount
/-! Actual common D3/D7 supercharges in the selected full D3
KSE family. The independent four internal gamma volume is
an involution commuting with the background D3 gate. A
gamma pair with one tangent and one orthogonal direction
swaps its signs inside the physical 16-real family.
-/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Dyon RankWall
open AdS5CFT4.Moduli
lemma nFour_quad:nFour=PlaneWave.quad (nid 0) (nid 1) (nid 2) (nid 3):=rfl
lemma nFour_sq:nFour*nFour=(1:M32):=by
 rw [nFour_quad];unfold PlaneWave.quad
 calc
  _=gPair (nid 0) (nid 1)*(gPair (nid 2) (nid 3)*gPair (nid 0) (nid 1))*gPair (nid 2) (nid 3):=by noncomm_ring
  _=(gPair (nid 0) (nid 1)*gPair (nid 0) (nid 1))*(gPair (nid 2) (nid 3)*gPair (nid 2) (nid 3)):=by
   rw [←pair_disjoint (by decide : nid 0≠nid 1) (by decide:nid 2≠nid 0)
    (by decide:nid 2≠nid 1) (by decide:nid 3≠nid 0) (by decide:nid 3≠nid 1)]
   noncomm_ring
  _=_:=by rw [gPair_sq (by decide),gPair_sq (by decide)];norm_num [sig10,nid,Janus.ji,neg_smul]
lemma nFour_even:evenOp nFour:=by rw [nFour_quad];exact PlaneWave.quad_even _ _ _ _
lemma nFour_comm:gate*nFour=nFour*gate:=by
 have H(a:Fin 6):Commute gate (N a):=gate_comm a
 exact ((H 0).mul_right (H 1)).mul_right ((H 2).mul_right (H 3))
lemma tangent_0:nFour*N 0= -(N 0*nFour):=by
 unfold N
 rw [nFour_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have E:legSign (nid 2) (nid 3) (nid 0)*legSign (nid 0) (nid 1) (nid 0)=(-1:ℂ):=by norm_num [legSign,nid,Janus.ji]
 rw [E,neg_one_smul]
lemma orthogonal_4:nFour*N 4=N 4*nFour:=by
 unfold N
 rw [nFour_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have E:legSign (nid 2) (nid 3) (nid 4)*legSign (nid 0) (nid 1) (nid 4)=(1:ℂ):=by norm_num [legSign,nid,Janus.ji]
 rw [E,one_smul]
def d7Swap:M32:=N 0*N 4
lemma d7Swap_sq:d7Swap*d7Swap= -(1:M32):=by
 unfold d7Swap
 calc
  _=N 0*(N 4*N 0)*N 4:=by noncomm_ring
  _= -((N 0*N 0)*(N 4*N 4)):=by rw [N_anti 4 0 (by decide)];noncomm_ring
  _=_:=by rw [N_sq,N_sq,one_mul]
lemma d7Swap_even:evenOp d7Swap:=by
 unfold d7Swap evenOp N
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma d7Swap_background:gate*d7Swap=d7Swap*gate:=by unfold d7Swap;rw [←mul_assoc,gate_comm,mul_assoc,gate_comm,←mul_assoc]
lemma d7Swap_anti:nFour*d7Swap= -(d7Swap*nFour):=by
 unfold d7Swap
 rw [←mul_assoc,tangent_0,neg_mul,mul_assoc,orthogonal_4,←mul_assoc]
def nOp:selected→ₗ[ℝ]selected:=restrictOp nFour nFour_even nFour_comm
def sOp7:selected→ₗ[ℝ]selected:=restrictOp d7Swap d7Swap_even d7Swap_background
lemma nOp_sq(v:selected):nOp (nOp v)=v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock nFour*ᵥ (leftBlock nFour*ᵥ v.val))=left v.val
 rw [←even_apply_left _ nFour_even,←even_apply_left _ nFour_even,Matrix.mulVec_mulVec,nFour_sq,Matrix.one_mulVec]
lemma sOp7_sq(v:selected):sOp7 (sOp7 v)= -v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock d7Swap*ᵥ (leftBlock d7Swap*ᵥ v.val))=left (-v.val)
 rw [←even_apply_left _ d7Swap_even,←even_apply_left _ d7Swap_even,Matrix.mulVec_mulVec,d7Swap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma nOp_sOp(v:selected):nOp (sOp7 v)= -sOp7 (nOp v):=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock nFour*ᵥ (leftBlock d7Swap*ᵥ v.val))=left (-(leftBlock d7Swap*ᵥ (leftBlock nFour*ᵥ v.val)))
 rw [←even_apply_left _ nFour_even,←even_apply_left _ d7Swap_even,Matrix.mulVec_mulVec,d7Swap_anti,
 Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ d7Swap_even,←even_apply_left _ nFour_even]
def d7Selected:Submodule ℝ selected:=signSpace nOp 1
theorem actual_d7_eight:Module.finrank ℝ d7Selected=8:=by
 have H:=half_dimension nOp sOp7 nOp_sq sOp7_sq nOp_sOp
 rw [actual_16] at H
 have E:=LinearEquiv.finrank_eq (swapSigns nOp sOp7 sOp7_sq nOp_sOp)
 change Module.finrank ℝ (signSpace nOp (-1))=Module.finrank ℝ d7Selected at E
 omega
lemma d7Selected_gate(v:selected):v∈d7Selected↔nFour*ᵥ left v.val=left v.val:=by
 unfold d7Selected
 rw [RankWall.pos_mem,even_apply_left _ nFour_even]
 constructor
 · intro H
   have E:=congrArg (fun w:selected=>w.val) H
   change leftBlock nFour*ᵥ v.val=v.val at E
   exact congrArg left E
 · intro H
   apply Subtype.ext
   change leftBlock nFour*ᵥ v.val=v.val
   exact left_inj_real H
theorem actual_d7_iff(A:D3Transverse→ℝ)(y:D3Transverse)(v:selected):
 d7Kappa (A y)*ᵥ physicalProbeSeed A y v=physicalProbeSeed A y v↔v∈d7Selected:=by
 rw [actual_d7kappa,Matrix.neg_mulVec,nFour_comm,←Matrix.mulVec_mulVec]
 have H:gate*ᵥ physicalProbeSeed A y v= -physicalProbeSeed A y v:=
    warp_gate A y _ ((selected_gate _).mp v.property)
 rw [H,Matrix.mulVec_neg,neg_neg,d7Selected_gate]
 unfold physicalProbeSeed epsWarp
 rw [Matrix.mulVec_smul,(smul_right_injective V32 (Real.exp_pos _).ne').eq_iff]
#print axioms nFour_sq
#print axioms d7Swap_anti
#print axioms actual_d7_eight
#print axioms actual_d7_iff
end AdS5CFT4.SUSY.IIBSpin.WarpD3
