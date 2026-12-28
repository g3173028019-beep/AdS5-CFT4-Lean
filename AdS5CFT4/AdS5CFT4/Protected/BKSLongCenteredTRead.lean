import AdS5CFT4.Protected.BKSLongCenteredVRead
import AdS5CFT4.Protected.BKSLongRawRLow
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncCenterWord_nil:ncCenterWord N []=1:=rfl
lemma ncRingWord_center_eq:ncRingWord (S (N:=N) (0:Fin 2)) (S 1)=ncCenterWord N:=by
 funext w;induction w with
 |nil=>rfl
 |cons b w ih=>rw [ncRingWord,ncCenterWord_cons,ih];fin_cases b <;>rfl
lemma ncT_center_words:ncT N=ncTW (ncCenterWord N):=by
 have H:ncT N=ncRingT (S (N:=N) (0:Fin 2)) (S 1):=by
   change ncT N=br (invCubic N 0) (S 0)
   rw [←ncCX_center,bks_br_center_right];rfl
 rw [H,ncRingT_words,ncRingWord_center_eq]
lemma nc_XCX_center_words:S (N:=N) (0:Fin 2)*ncC N*S 0=ncCenterWord N [0,0,1,0]-ncCenterWord N [0,1,0,0]:=by
 rw [ncC_center]
 simp only [invComm,br,ncCenterWord_cons,ncCenterWord_nil,Matrix.mul_one];noncomm_ring
def ncB(N:ℕ):Poly 2 N:=trace (S (N:=N) (0:Fin 2)*S 1)
def ncD(N:ℕ):Poly 2 N:=trace (S (N:=N) (0:Fin 2)*(S 0*S 0))
def ncE(N:ℕ):Poly 2 N:=trace (S (N:=N) (0:Fin 2)*(S 0*S 1))
def ncPmat(N:ℕ):Mat N (Poly 2 N):=S (N:=N) (0:Fin 2)*(S 0*S 1)+S 1*(S 0*S 0)
lemma ncV_T_X(hN:0<N):ncV 0 (ncT N)=(3*(N:Poly 2 N))•ncCX N-(N:Poly 2 N)•ncPmat N-(2*ncA N)•S 1-(4*ncB N)•S 0+(2*ncE N)•1:=by
 rw [ncT_center_words]
 simp only [ncTW,map_add,map_sub,map_nsmul,actual_ncCenterV_word]
 simp only [ncCenterVRead,ncCenterWord_cons,ncCenterWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,sub_zero,zero_sub,S_trace hN,zero_smul,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc,←Nat.cast_smul_eq_nsmul ℂ]
 apply Matrix.ext;intro i j
 simp only [ncCX_center,invCubic,invComm,br,mul_sub,sub_mul,ncPmat,ncA,invCoord,Matrix.cons_val_zero,ncB,ncE,Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_natCast,map_ofNat,Matrix.trace_mul_comm (S (N:=N) (1:Fin 2)) (S 0),nc_trace_cyclic3,nc_trace_cyclic3b]
 ring
lemma ncV_T_Y(hN:0<N):ncV 1 (ncT N)=(2*(N:Poly 2 N))•(S (N:=N) (0:Fin 2)*(S 0*S 0))+(6*ncA N)•S 0-(2*ncD N)•1:=by
 rw [ncT_center_words]
 simp only [ncTW,map_add,map_sub,map_nsmul,actual_ncCenterV_word]
 simp only [ncCenterVRead,ncCenterWord_cons,ncCenterWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,sub_zero,zero_sub,S_trace hN,zero_smul,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc,←Nat.cast_smul_eq_nsmul ℂ]
 apply Matrix.ext;intro i j
 simp only [ncA,invCoord,Matrix.cons_val_zero,ncD,Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_natCast,map_ofNat]
 ring
lemma ncV_XCX_X(hN:0<N):ncV 0 (S (N:=N) (0:Fin 2)*ncC N*S 0)= -(N:Poly 2 N)•ncCX N+(2*ncB N)•S 0:=by
 rw [nc_XCX_center_words]
 simp only [map_sub,actual_ncCenterV_word]
 simp only [ncCenterVRead,ncCenterWord_cons,ncCenterWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,sub_zero,zero_sub,S_trace hN,zero_smul,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc]
 apply Matrix.ext;intro i j
 simp only [ncCX_center,invCubic,invComm,br,mul_sub,sub_mul,ncB,Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace_mul_comm (S (N:=N) (1:Fin 2)) (S 0),nc_trace_cyclic3,nc_trace_cyclic3b]
 ring
lemma ncV_XCX_Y(hN:0<N):ncV 1 (S (N:=N) (0:Fin 2)*ncC N*S 0)= -(2*ncA N)•S 0:=by
 rw [nc_XCX_center_words]
 simp only [map_sub,actual_ncCenterV_word]
 simp only [ncCenterVRead,ncCenterWord_cons,ncCenterWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,sub_zero,zero_sub,S_trace hN,zero_smul,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc]
 apply Matrix.ext;intro i j
 simp only [ncA,invCoord,Matrix.cons_val_zero,Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
 ring
#print axioms ncV_T_X
#print axioms ncV_T_Y
#print axioms ncV_XCX_X
#print axioms ncV_XCX_Y
end AdS5CFT4.Protected.TwoLoopBPS
