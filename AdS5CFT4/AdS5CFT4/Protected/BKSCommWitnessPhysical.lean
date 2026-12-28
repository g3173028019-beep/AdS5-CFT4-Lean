import AdS5CFT4.Protected.BKSCommWitnessDirectProbe
import AdS5CFT4.Protected.L5BKSTwoLoopEigen
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical BigOperators
lemma actual_ncSource_read(N:ℕ):ncSource N=(trace (S (N:=N) (0:Fin 2)*S 0))^2*trace (S (N:=N) (1:Fin 2)*S 1):=by
 simp only [ncSource,ncSeed,map_mul,map_pow,invPull_X,invCoord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
lemma actual_ncSource_gauss(N:ℕ)(u v:Fin N):totalGauss u v (ncSource N)=0:=actual_inv_gauss ncSeed u v
lemma ncSeed_D23:D2 0 1 (ncSource 3)=C (-16:ℂ)*(ncA 3*ncK 3):=by
 rw [actual_ncSeed_D2 (by decide),←ncK_seed]
 simp only [map_neg,map_ofNat]
lemma ncSeed_D43:D4 (ncSource 3)=C (192:ℂ)*(ncA 3*ncK 3)-C (32:ℂ)*ncR 3:=by
 rw [actual_ncSeed_D4 (by decide),←ncK_seed,←ncR_seed]
 norm_num [show (MvPolynomial.C (192:ℂ):Poly 2 3)=192 by exact map_ofNat MvPolynomial.C 192,show (MvPolynomial.C (32:ℂ):Poly 2 3)=32 by exact map_ofNat MvPolynomial.C 32]
theorem actual_ncCommEval:ncEvalHom (D2 0 1 (D4 (ncSource 3))-D4 (D2 0 1 (ncSource 3)))= -3072:=by
 rw [ncSeed_D43,ncSeed_D23,bks_D2_sub,bks_D2_C,bks_D2_C,bks_D4_C,map_sub,map_sub,map_mul,map_mul,map_mul,actual_ncEval_D2AK,actual_ncEval_D2R,actual_ncEval_D4AK]
 norm_num [ncEvalHom]
theorem actual_BKS_D2_D4_noncommute:D2 0 1 (D4 (ncSource 3))≠D4 (D2 0 1 (ncSource 3)):=by
 intro H
 have T:=actual_ncCommEval
 rw [H,sub_self,map_zero] at T
 norm_num at T
#print axioms actual_ncSource_read
#print axioms actual_ncSource_gauss
#print axioms actual_ncCommEval
#print axioms actual_BKS_D2_D4_noncommute
end AdS5CFT4.Protected.TwoLoopBPS
