import AdS5CFT4.Protected.BKSLongRelativePencil
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 D4_sub)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
lemma ncD4_add(F G:Poly 2 N):D4 (F+G)=D4 F+D4 G:=by
 have H:D4 (-G)= -D4 G:=by rw [show -G=C (-1:ℂ)*G by simp,bks_D4_C];simp
 rw [show F+G=F-(-G) by abel,D4_sub,H];abel
lemma ncAllState_scale(c:ℂ)(v:Fin 3→ℂ):ncAllRankState N (c•v)=C c*ncAllRankState N v:=by
 unfold ncAllRankState;rw [mul_sum];apply sum_congr rfl;intro j _;simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
theorem actual_ncAllState_D2(hN:0<N)(v:Fin 3→ℂ):D2 0 1 (ncAllRankState N v)=ncAllRankState N (ncLongM2 N*ᵥv):=by
 unfold ncAllRankState
 simp only [Fin.sum_univ_three,ncD2_add,bks_D2_C,actual_ncLongBasis_D2 hN,Matrix.mulVec,dotProduct,map_mul,map_add]
 ring
theorem actual_ncAllState_D4(hN:0<N)(v:Fin 3→ℂ):D4 (ncAllRankState N v)=ncAllRankState N (ncLongM4 N*ᵥv):=by
 unfold ncAllRankState
 simp only [Fin.sum_univ_three,ncD4_add,bks_D4_C,actual_ncLongBasis_D4 hN,Matrix.mulVec,dotProduct,map_mul,map_add]
 ring
def ncRelBasis(N:ℕ)(i:Fin 3):Poly 2 N:=ncAllRankState N (fun k=>ncRelV (N:ℂ) k i)
lemma ncRelM2col(N:ℕ)(i:Fin 3):ncLongM2 N*ᵥ(fun k=>ncRelV (N:ℂ) k i)=fun k=>ncRelW (N:ℂ) k i:=by
 funext k
 have T:=congrArg (fun M:Mat 3 ℂ=>M k i) (ncRel_M2 N)
 simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct] using T
lemma ncRelM4col(N:ℕ)(i:Fin 3):ncLongM4 N*ᵥ(fun k=>ncRelV (N:ℂ) k i)=ncRelRate (N:ℂ) i•(fun k=>ncRelW (N:ℂ) k i):=by
 funext k
 have T:=congrArg (fun M:Mat 3 ℂ=>M k i) (ncRel_M4 N)
 rw [Matrix.mul_diagonal] at T
 simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm] using T
theorem actual_ncRelBasis_D2(hN:0<N)(i:Fin 3):D2 0 1 (ncRelBasis N i)=ncAllRankState N (fun k=>ncRelW (N:ℂ) k i):=by rw [ncRelBasis,actual_ncAllState_D2 hN,ncRelM2col]
theorem actual_ncRelBasis_D4(hN:0<N)(i:Fin 3):D4 (ncRelBasis N i)=C (ncRelRate (N:ℂ) i)*D2 0 1 (ncRelBasis N i):=by
 rw [actual_ncRelBasis_D2 hN,ncRelBasis,actual_ncAllState_D4 hN,ncRelM4col,ncAllState_scale]
lemma ncAllState_inner(v w:Fin 3→ℂ):Gaussian.inner (ncAllRankState N v) (ncAllRankState N w)=∑i:Fin 3,conj (v i)*(ncGramMatrix N*ᵥw) i:=by
 rw [show ncAllRankState N v=∑i:Fin 3,C (v i)*ncLongBasis N i by rfl,inner_sum_left]
 simp only [inner_const_mul_actual_left,ncStateGramRead]
theorem actual_ncRelBasis_D2Gram(hN:2≤N)(i j:Fin 3):Gaussian.inner (ncRelBasis N i) (D2 0 1 (ncRelBasis N j))=((4*((N:ℂ)^2-1))•diagonal (ncRelWeight (N:ℂ)):Mat 3 ℂ) i j:=by
 rw [actual_ncRelBasis_D2 (by omega),ncRelBasis,ncAllState_inner]
 simp only [ncRelV_real]
 have T:(∑k:Fin 3,ncRelV (N:ℂ) k i*(ncGramMatrix N*ᵥ(fun r=>ncRelW (N:ℂ) r j)) k)=((ncRelV (N:ℂ)).transpose*(ncGramMatrix N*ncRelW (N:ℂ))) i j:=by
   simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct]
 rw [T,actual_ncGram_absolute hN,smul_mul_assoc,mul_smul_comm,ncRel_QGram]
lemma ncRelW_col_nonzero(hN:4≤N)(i:Fin 3):(fun k=>ncRelW (N:ℂ) k i)≠(0:Fin 3→ℂ):=by
 intro H
 have E:=congrArg (fun v:Fin 3→ℂ=>v 2) H
 have hn:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have D:=ncDen_nonzero (N:=N) (by omega)
 fin_cases i
 · change 80*(N:ℂ)*(3*(N:ℂ)^2-2)=0 at E;exact (mul_ne_zero (mul_ne_zero (by norm_num) hn) D) E
 · change 40*(N:ℂ)*(3*(N:ℂ)^2-2)=0 at E;exact (mul_ne_zero (mul_ne_zero (by norm_num) hn) D) E
 · change 40*(N:ℂ)*(3*(N:ℂ)^2-2)=0 at E;exact (mul_ne_zero (mul_ne_zero (by norm_num) hn) D) E
theorem actual_ncRel_D2_nonzero(hN:4≤N)(i:Fin 3):D2 0 1 (ncRelBasis N i)≠0:=by
 rw [actual_ncRelBasis_D2 (by omega)]
 exact actual_ncAllRankState_nonzero hN _ (ncRelW_col_nonzero hN i)
#print axioms actual_ncAllState_D2
#print axioms actual_ncAllState_D4
#print axioms actual_ncRelBasis_D4
#print axioms actual_ncRelBasis_D2Gram
#print axioms actual_ncRel_D2_nonzero
end AdS5CFT4.Protected.TwoLoopBPS
