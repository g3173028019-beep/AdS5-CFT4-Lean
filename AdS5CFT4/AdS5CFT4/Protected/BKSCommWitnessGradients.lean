import AdS5CFT4.Protected.BKSRawWordDivergence
import AdS5CFT4.Protected.BKSInvariantDirectMatrices
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (trace_br_first)
open scoped Classical BigOperators
variable {N:ℕ}
def ncX(N:ℕ):Mat N (Poly 2 N):=Z 0
def ncY(N:ℕ):Mat N (Poly 2 N):=Z 1
def ncC(N:ℕ):Mat N (Poly 2 N):=br (ncX N) (ncY N)
def ncCX(N:ℕ):Mat N (Poly 2 N):=br (ncC N) (ncX N)
def ncCY(N:ℕ):Mat N (Poly 2 N):=br (ncC N) (ncY N)
def ncT(N:ℕ):Mat N (Poly 2 N):=br (ncCX N) (ncX N)
def ncK(N:ℕ):Poly 2 N:=trace (ncC N*ncC N)
def ncR(N:ℕ):Poly 2 N:=trace (ncCX N*ncCX N)
lemma ncC_center:ncC N=invComm N:=(bks_br_center (N:=N) (0:Fin 2) 1).symm
lemma ncCX_center:ncCX N=invCubic N 0:=by rw [invCubic,bks_br_center_right,←ncC_center];rfl
lemma ncCY_center:ncCY N=invCubic N 1:=by rw [invCubic,bks_br_center_right,←ncC_center];rfl
lemma nc_dm_br(a:Fin 2)(p:Ix N)(A B:Mat N (Poly 2 N)):dm a p (br A B)=br (dm a p A) B+br A (dm a p B):=by unfold br;rw [dm_sub,dm_mul,dm_mul];noncomm_ring
lemma ncC_dmX(p:Ix N):dm 0 p (ncC N)=br (E p) (ncY N):=by
 unfold ncC ncX ncY;rw [nc_dm_br,dm_Z,dm_Z];norm_num [br] <;>abel
lemma ncC_dmY(p:Ix N):dm 1 p (ncC N)=br (ncX N) (E p):=by
 unfold ncC ncX ncY;rw [nc_dm_br,dm_Z,dm_Z];norm_num [br] <;>abel
lemma ncCX_dmX(p:Ix N):dm 0 p (ncCX N)=br (br (E p) (ncY N)) (ncX N)+br (ncC N) (E p):=by
 rw [ncCX,nc_dm_br,ncC_dmX];simp [ncX,dm_Z]
lemma ncCX_dmY(p:Ix N):dm 1 p (ncCX N)=br (br (ncX N) (E p)) (ncX N):=by
 rw [ncCX,nc_dm_br,ncC_dmY];norm_num [ncX,dm_Z,br]
lemma nc_trace_Eleft{R:Type*}[CommRing R](A:Mat N R)(p:Ix N):trace ((E p:Mat N R)*A)=A p.2 p.1:=by rw [Matrix.trace_mul_comm,traceE]
lemma nc_grad_square(a:Fin 2)(A:Mat N (Poly 2 N))(i j:Fin N):ncGrad a (trace (A*A)) i j=2*trace (dm a (j,i) A*A):=by
 change pderiv (a,(j,i)) (trace (A*A))=_
 rw [dm_trace,dm_mul,Matrix.trace_add,Matrix.trace_mul_comm A (dm a (j,i) A)];ring
lemma ncGrad_KX:ncGrad 0 (ncK N)=(-2:ℂ)•ncCY N:=by
 apply Matrix.ext;intro i j
 rw [ncK,nc_grad_square,ncC_dmX,trace_br_first,nc_trace_Eleft]
 have H:br (ncY N) (ncC N)= -ncCY N:=by unfold ncCY br;abel
 rw [H,Matrix.neg_apply]
 simp [Matrix.smul_apply,MvPolynomial.smul_eq_C_mul, show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2] <;>ring
lemma ncGrad_KY:ncGrad 1 (ncK N)=(2:ℂ)•ncCX N:=by
 apply Matrix.ext;intro i j
 rw [ncK,nc_grad_square,ncC_dmY,trace_br_sew,nc_trace_Eleft]
 simp [ncCX,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul, show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2]
lemma ncGrad_RX:ncGrad 0 (ncR N)=(2:ℂ)•(br (ncT N) (ncY N)+br (ncCX N) (ncC N)):=by
 apply Matrix.ext;intro i j
 rw [ncR,nc_grad_square,ncCX_dmX,add_mul,Matrix.trace_add]
 rw [trace_br_first (br (E (j,i)) (ncY N)) (ncX N) (ncCX N),trace_br_first (E (j,i)) (ncY N) (br (ncX N) (ncCX N)),trace_br_sew (ncC N) (E (j,i)) (ncCX N)]
 have H:br (ncY N) (br (ncX N) (ncCX N))=br (ncT N) (ncY N):=by unfold ncT br;noncomm_ring
 rw [H,nc_trace_Eleft,nc_trace_Eleft]
 simp [Matrix.smul_apply,Matrix.add_apply,MvPolynomial.smul_eq_C_mul, show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2] <;>ring
lemma ncGrad_RY:ncGrad 1 (ncR N)=(-2:ℂ)•br (ncT N) (ncX N):=by
 apply Matrix.ext;intro i j
 rw [ncR,nc_grad_square,ncCX_dmY,trace_br_first,trace_br_sew,nc_trace_Eleft]
 have H:br (br (ncX N) (ncCX N)) (ncX N)= -br (ncT N) (ncX N):=by unfold ncT br;noncomm_ring
 rw [H,Matrix.neg_apply]
 simp [Matrix.smul_apply,MvPolynomial.smul_eq_C_mul, show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2] <;>ring
#print axioms ncGrad_KX
#print axioms ncGrad_KY
#print axioms ncGrad_RX
#print axioms ncGrad_RY
end AdS5CFT4.Protected.TwoLoopBPS
