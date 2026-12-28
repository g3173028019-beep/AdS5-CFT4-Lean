import AdS5CFT4.Protected.BKSLongSGradient
import AdS5CFT4.Protected.BKSLongCenteredLeftRead
import AdS5CFT4.Protected.BKSLongCenteredTRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def ncSGradYW{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=2•w [0,0,1,0,0]-w [0,1,0,0,0]-w [0,0,0,1,0]
def ncSGradXW{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=2•w [1,0,0,1,0]-w [1,0,1,0,0]-w [0,0,1,0,1]+2•w [0,1,0,0,1]-w [0,1,0,1,0]-w [1,0,0,0,1]
lemma ncSGradYW_read{R:Type*}[Ring R](x y:R):ncRingBr (x*ncRingBr x y*x) x=ncSGradYW (ncRingWord x y):=by
 simp only [ncSGradYW,ncRingWord,ncRingBr,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one];noncomm_ring <;> simp only [←nsmul_eq_mul] <;>abel
lemma ncSGradXW_read{R:Type*}[Ring R](x y:R):ncRingBr y (x*ncRingBr x y*x)+ncRingBr x y*x*ncRingBr x y=ncSGradXW (ncRingWord x y):=by
 simp only [ncSGradXW,ncRingWord,ncRingBr,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one];noncomm_ring <;> simp only [←nsmul_eq_mul] <;>abel
lemma ncSGradY_words:br (S (N:=N) (0:Fin 2)*ncC N*S 0) (S 0)=ncSGradYW (ncCenterWord N):=by
 have H:=ncSGradYW_read (S (N:=N) (0:Fin 2)) (S 1)
 rw [ncRingWord_center_eq] at H
 simpa only [ncRingBr,ncC_center,invComm,br] using H
lemma ncSGradX_words:br (S (N:=N) (1:Fin 2)) (S 0*ncC N*S 0)+ncC N*S 0*ncC N=ncSGradXW (ncCenterWord N):=by
 have H:=ncSGradXW_read (S (N:=N) (0:Fin 2)) (S 1)
 rw [ncRingWord_center_eq] at H
 simpa only [ncRingBr,ncC_center,invComm,br] using H
lemma ncLeft_S_cut(hN:0<N):ncLeft 0 (ncSGradYW (ncCenterWord N))-ncLeft 1 (ncSGradXW (ncCenterWord N))=(N:Poly 2 N)•ncT N+ncA N•ncC N-ic 2 N•br (ncC N) (S (N:=N) (0:Fin 2)*S 0):=by
 rw [ncT_center_words,ncC_center]
 simp only [ncSGradYW,ncSGradXW,map_add,map_sub,map_nsmul,actual_ncCenterL_word]
 simp only [ncCenterLRead,ncTW,ncCenterWord_cons,ncCenterWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,sub_zero,zero_sub,S_trace hN,zero_smul,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc,←Nat.cast_smul_eq_nsmul ℂ]
 apply Matrix.ext;intro i j
 simp only [ncA,invCoord,Matrix.cons_val_zero,invComm,br,mul_sub,sub_mul,Matrix.mul_assoc,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_natCast,map_ofNat,Matrix.trace_mul_comm (S (N:=N) (1:Fin 2)) (S 0),nc_trace_cyclic3,nc_trace_cyclic3b]
 simp only [nc_trace_cyclic4a,nc_trace_cyclic4b,nc_trace_cyclic4c]
 ring
lemma ncLeftY_Scenter:ncLeft 1 ((2*ic 2 N*ncF5 N)•(1:Mat N (Poly 2 N)))= (2*ic 2 N)•br (ncC N) (S (N:=N) (0:Fin 2)*S 0):=by
 have T:ncLeft (N:=N) 1 (1:Mat N (Poly 2 N))=0:=by simpa only [ncCenterWord_nil,ncCenterLRead] using (actual_ncCenterL_word (N:=N) 1 [])
 rw [ncLeft_smulPoly,T,smul_zero,zero_add,Matrix.mul_one]
 apply Matrix.ext;intro i j
 change pderiv (1,(j,i)) (2*ic 2 N*ncF5 N)=((2*ic 2 N)•br (ncC N) (S (N:=N) (0:Fin 2)*S 0)) i j
 have H:=congrArg (fun M:Mat N (Poly 2 N)=>M i j) (ncGrad_F5Y (N:=N))
 change pderiv (1,(j,i)) (ncF5 N)=_ at H
 rw [pderiv_mul]
 have D:pderiv (1,(j,i)) (2*ic 2 N)=0:=by simp only [ic,pderiv_mul,show (2:Poly 2 N)=C (2:ℂ) by exact (map_ofNat MvPolynomial.C 2).symm,pderiv_C,zero_mul,mul_zero,add_zero]
 rw [D,zero_mul,zero_add,H,Matrix.smul_apply,smul_eq_mul]
theorem actual_ncLow_S(hN:0<N):bksLowRead 0 1 (ncS4 N)=(2*(N:ℂ))•ncT N+(2:ℂ)•(ncA N•ncC N):=by
 rw [actual_nc_low,ncGrad_SY,ncGrad_SX,ncSGradY_words,ncSGradX_words,map_smul,map_sub,map_smul,ncLeftY_Scenter]
 have H : (2:ℂ)•ncLeft 0 (ncSGradYW (ncCenterWord N)) - ((2:ℂ)•ncLeft 1 (ncSGradXW (ncCenterWord N))-(2*ic 2 N)•br (ncC N) (S (N:=N) (0:Fin 2)*S 0))=(2:ℂ)•(ncLeft 0 (ncSGradYW (ncCenterWord N))-ncLeft 1 (ncSGradXW (ncCenterWord N)))+(2*ic 2 N)•br (ncC N) (S (N:=N) (0:Fin 2)*S 0):=by rw [smul_sub];abel
 rw [H,ncLeft_S_cut hN]
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_mul,map_natCast,map_ofNat]
 ring
#print axioms ncLeft_S_cut
#print axioms ncLeftY_Scenter
#print axioms actual_ncLow_S
end AdS5CFT4.Protected.TwoLoopBPS
