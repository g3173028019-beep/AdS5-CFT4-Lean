import AdS5CFT4.SUSY.D3KSEProbeGeometry
/-! Actual commuting Clifford gates of D3(0123) and
orthogonal D3'(0145), with genuine complementary exchange
inside the original selected sixteen supercharges. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Dyon
lemma orth_quad:orthWord=PlaneWave.quad (wid 0) (wid 1) (nid 0) (nid 1):=rfl
lemma orthWord_sq:orthWord*orthWord= -(1:M32):=by
 rw [orth_quad]
 unfold PlaneWave.quad
 calc
  _=gPair (wid 0) (wid 1)*(gPair (nid 0) (nid 1)*gPair (wid 0) (wid 1))*gPair (nid 0) (nid 1):=by noncomm_ring
  _=(gPair (wid 0) (wid 1)*gPair (wid 0) (wid 1))*(gPair (nid 0) (nid 1)*gPair (nid 0) (nid 1)):=by
   rw [←pair_disjoint (by decide : wid 0≠wid 1) (by decide:nid 0≠wid 0) (by decide:nid 0≠wid 1)
    (by decide:nid 1≠wid 0) (by decide:nid 1≠wid 1)]
   noncomm_ring
  _=_:=by rw [gPair_sq (by decide),gPair_sq (by decide)];norm_num [sig10,wid,nid,Janus.ji,neg_smul]
lemma orthGate_sq:orthGate*orthGate=1:=by
 unfold orthGate
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,orthWord_sq,neg_one_smul,neg_neg]
lemma orthGate_even:evenOp orthGate:=by unfold orthGate;rw [orth_quad];exact evenSmul _ (PlaneWave.quad_even _ _ _ _)
lemma shared_pair(A B C:M32)(AB:A*B=B*A)(AC:A*C=C*A)(BC:B*C=C*B):
 (A*B)*(A*C)=(A*C)*(A*B):=by
 calc
  _=A*(B*A)*C:=by noncomm_ring
  _=(A*A)*(B*C):=by rw [←AB];noncomm_ring
  _=(A*A)*(C*B):=by rw [BC]
  _=A*(C*A)*B:=by rw [←AC];noncomm_ring
  _=_:=by noncomm_ring
lemma W_orth:W*orthWord=orthWord*W:=by
 rw [W_quad,orth_quad]
 unfold PlaneWave.quad
 apply shared_pair
 · exact pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
 · exact pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
 · exact pair_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
theorem gates_commute:gate*orthGate=orthGate*gate:=by
 unfold gate orthGate
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,W_orth]
def orthSwap:M32:=N 0*N 2
lemma orthSwap_sq:orthSwap*orthSwap= -(1:M32):=by
 unfold orthSwap
 calc
  _=N 0*(N 2*N 0)*N 2:=by noncomm_ring
  _= -((N 0*N 0)*(N 2*N 2)):=by rw [N_anti 2 0 (by decide)];noncomm_ring
  _=_:=by rw [N_sq,N_sq,one_mul]
lemma orthSwap_even:evenOp orthSwap:=by
 unfold orthSwap evenOp N
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma swap_background:gate*orthSwap=orthSwap*gate:=by
 unfold orthSwap
 rw [←mul_assoc,gate_comm,mul_assoc,gate_comm,←mul_assoc]
lemma orth_anti_0:orthWord*N 0= -(N 0*orthWord):=by
 unfold N
 rw [orth_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have E:legSign (nid 0) (nid 1) (nid 0)*legSign (wid 0) (wid 1) (nid 0)=(-1:ℂ):=by norm_num [legSign,nid,wid,Janus.ji]
 rw [E,neg_one_smul]
lemma orth_comm_2:orthWord*N 2=N 2*orthWord:=by
 unfold N
 rw [orth_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have E:legSign (nid 0) (nid 1) (nid 2)*legSign (wid 0) (wid 1) (nid 2)=(1:ℂ):=by norm_num [legSign,nid,wid,Janus.ji]
 rw [E,one_smul]
lemma swap_orth:orthGate*orthSwap= -(orthSwap*orthGate):=by
 unfold orthGate orthSwap
 rw [smul_mul_assoc,mul_smul_comm,←mul_assoc,orth_anti_0,neg_mul,mul_assoc,orth_comm_2,←mul_assoc,smul_neg]
#print axioms orthGate_sq
#print axioms gates_commute
#print axioms orthSwap_sq
#print axioms swap_background
#print axioms swap_orth
end AdS5CFT4.SUSY.IIBSpin.WarpD3
