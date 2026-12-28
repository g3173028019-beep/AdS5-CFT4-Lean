import AdS5CFT4.SUSY.JanusClifford
import AdS5CFT4.SUSY.PPWaveKSEVolume
/-! Actual 4+6 Lorentz Clifford split used by the full warped
D3 KSE. Reuse previously verified oriented ten-dimensional
volume, not a new matrix ansatz. Γ labels are frame-lower;
raising the time index changes its sign. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Dyon
def wid(i:Fin 4):I10:=Sum.inl (Fin.castLE (by decide:4≤5) i)
def nid(a:Fin 6):I10:=Janus.ji a.succ
def P(i:Fin 4):M32:=g10 (wid i)
def N(a:Fin 6):M32:=g10 (nid a)
abbrev W:M32:=Janus.wallVolume
abbrev B:M32:=Janus.B0
lemma nid_inj:Function.Injective nid:=by intro a b E;fin_cases a <;>fin_cases b <;>simp [nid,Janus.ji] at E ⊢
lemma wid_inj:Function.Injective wid:=by intro a b E;fin_cases a <;>fin_cases b <;>simp [wid] at E ⊢
lemma N_sq(a:Fin 6):N a*N a=1:=Janus.g_sq a.succ
lemma N_anti(a b:Fin 6)(h:a≠b):N a*N b= -(N b*N a):=by unfold N;exact g10_anti (fun E=>h (nid_inj E))
lemma P_anti(i j:Fin 4)(h:i≠j):P i*P j= -(P j*P i):=by unfold P;exact g10_anti (fun E=>h (wid_inj E))
lemma PN_anti(i:Fin 4)(a:Fin 6):P i*N a= -(N a*P i):=by
 unfold P N
 apply g10_anti
 fin_cases i <;>fin_cases a <;>decide
lemma W_quad:W=PlaneWave.quad (wid 0) (wid 1) (wid 2) (wid 3):=rfl
lemma W_sq:W*W= -(1:M32):=by
 rw [W_quad]
 unfold PlaneWave.quad
 calc
  _=gPair (wid 0) (wid 1)*(gPair (wid 2) (wid 3)*gPair (wid 0) (wid 1))*gPair (wid 2) (wid 3):=by noncomm_ring
  _=(gPair (wid 0) (wid 1)*gPair (wid 0) (wid 1))*(gPair (wid 2) (wid 3)*gPair (wid 2) (wid 3)):=by
   rw [←pair_disjoint (by decide : wid 0≠wid 1) (by decide:wid 2≠wid 0) (by decide:wid 2≠wid 1)
    (by decide:wid 3≠wid 0) (by decide:wid 3≠wid 1)]
   noncomm_ring
  _=_:=by rw [gPair_sq (by decide),gPair_sq (by decide)];norm_num [sig10,wid,neg_smul]
lemma W_anti(i:Fin 4):W*P i= -(P i*W):=by
 unfold P
 rw [W_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have H:legSign (wid 2) (wid 3) (wid i)*legSign (wid 0) (wid 1) (wid i)=(-1:ℂ):=by
  fin_cases i <;>norm_num [legSign,wid]
 rw [H,neg_one_smul]
lemma W_comm(a:Fin 6):W*N a=N a*W:=by
 unfold N
 rw [W_quad,PlaneWave.quad_move _ _ _ _ _ (by decide) (by decide)]
 have H:legSign (wid 2) (wid 3) (nid a)*legSign (wid 0) (wid 1) (nid a)=(1:ℂ):=by
  fin_cases a <;>norm_num [legSign,wid,nid,Janus.ji]
 rw [H,one_smul]
lemma W_even:evenOp W:=by rw [W_quad];exact PlaneWave.quad_even _ _ _ _
lemma W_real:realOperator W:=by
 rw [W_quad]
 unfold PlaneWave.quad gPair
 exact realOp_mul (realOp_mul (Majorana_Clifford _) (Majorana_Clifford _)) (realOp_mul (Majorana_Clifford _) (Majorana_Clifford _))
def gate:M32:=Complex.I • W
lemma gate_sq:gate*gate=1:=by unfold gate;rw [smul_mul_assoc,mul_smul_comm,smul_smul,W_sq,Complex.I_mul_I,neg_smul,one_smul,neg_neg]
lemma gate_even:evenOp gate:=evenSmul _ W_even
lemma gate_anti(i:Fin 4):gate*P i= -(P i*gate):=by unfold gate;rw [smul_mul_assoc,mul_smul_comm,W_anti,smul_neg]
lemma gate_comm(a:Fin 6):gate*N a=N a*gate:=by unfold gate;rw [smul_mul_assoc,mul_smul_comm,W_comm]
def slash(d:Fin 6→ℝ):M32:=∑a,(d a:ℂ) • N a
lemma gate_slash(d:Fin 6→ℝ):gate*slash d=slash d*gate:=by
 unfold slash
 simp_rw [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,gate_comm]
lemma W_slash(d:Fin 6→ℝ):W*slash d=slash d*W:=by
 unfold slash
 simp_rw [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,W_comm]
lemma P_slash(i:Fin 4)(d:Fin 6→ℝ):P i*slash d= -(slash d*P i):=by
 unfold slash
 simp_rw [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,PN_anti,smul_neg,Finset.sum_neg_distrib]
#print axioms W_sq
#print axioms W_anti
#print axioms gate_sq
#print axioms P_slash
end AdS5CFT4.SUSY.IIBSpin.WarpD3
