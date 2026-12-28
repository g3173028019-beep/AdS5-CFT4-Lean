import AdS5CFT4.Protected.BKSCommWitnessGradients
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncCX_words:ncCX N=ncWord N [0,1,0]+ncWord N [0,1,0]-ncWord N [1,0,0]-ncWord N [0,0,1]:=by
 simp only [ncCX,ncC,ncX,ncY,br,ncWord_cons,ncWord_nil,Matrix.mul_one];noncomm_ring
lemma ncCY_words:ncCY N=ncWord N [0,1,1]+ncWord N [1,1,0]-ncWord N [1,0,1]-ncWord N [1,0,1]:=by
 simp only [ncCY,ncC,ncX,ncY,br,ncWord_cons,ncWord_nil,Matrix.mul_one];noncomm_ring
lemma ncLeft_comm_sum:ncLeft 0 (ncCX N)+ncLeft 1 (ncCY N)=(-3*(N:Poly 2 N))•ncC N:=by
 rw [ncCX_words,ncCY_words]
 simp only [map_add,map_sub,actual_ncLeft_word]
 simp only [ncLeftRead,ncWord_cons,ncWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,Matrix.trace_one,Fintype.card_fin]
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,ncC,ncX,ncY,br,Matrix.trace_mul_comm (Z (N:=N) (1:Fin 2)) (Z 0)]
 ring
theorem actual_ncLow_K:bksLowRead 0 1 (ncK N)=(-6*(N:Poly 2 N))•ncC N:=by
 rw [actual_nc_low,ncGrad_KY,ncGrad_KX,map_smul,map_smul,neg_smul,sub_neg_eq_add,←smul_add,ncLeft_comm_sum]
 apply Matrix.ext;intro i j
 simp [Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,show MvPolynomial.C (2:ℂ)=(2:Poly 2 N) by exact map_ofNat MvPolynomial.C 2] <;>ring
#print axioms ncLeft_comm_sum
#print axioms actual_ncLow_K
end AdS5CFT4.Protected.TwoLoopBPS
