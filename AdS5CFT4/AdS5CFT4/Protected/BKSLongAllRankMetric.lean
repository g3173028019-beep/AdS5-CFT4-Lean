import AdS5CFT4.Protected.BKSLongAllRankMatrix
import AdS5CFT4.Protected.BKSLongMetricEliminate
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset
open AdS5CFT4.SUSY.SL2Finite
open scoped BigOperators
variable {N:ℕ}
lemma ncGramM2_entry(hN:0<N)(i j:Fin 3): (∑k:Fin 3,ncLongM2 N k i*ncGramMatrix N k j)=∑k:Fin 3,ncGramMatrix N i k*ncLongM2 N k j:=by
 have T:=congrArg (fun M:Mat 3 ℂ=>M i j) (actual_ncGramM2 hN)
 simpa only [Matrix.mul_apply,Matrix.transpose_apply] using T
lemma ncGramM4_entry(hN:0<N)(i j:Fin 3): (∑k:Fin 3,ncLongM4 N k i*ncGramMatrix N k j)=∑k:Fin 3,ncGramMatrix N i k*ncLongM4 N k j:=by
 have T:=congrArg (fun M:Mat 3 ℂ=>M i j) (actual_ncGramM4 hN)
 simpa only [Matrix.mul_apply,Matrix.transpose_apply] using T
lemma actual_ncGram_sym(hN:0<N):ncGramMatrix N 1 0=ncGramMatrix N 0 1 ∧ ncGramMatrix N 2 1=ncGramMatrix N 1 2 ∧ ncGramMatrix N 2 0=ncGramMatrix N 0 2:=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have E0:=ncGramM2_entry hN 0 0
 have E1:=ncGramM2_entry hN 1 1
 have E2:=ncGramM2_entry hN 2 2
 norm_num [ncLongM2,Fin.sum_univ_three] at E0 E1 E2
 have X:ncGramMatrix N 1 0=ncGramMatrix N 0 1:=by linear_combination (-1/8:ℂ)*E0
 rw [X] at E1
 have Y:(N:ℂ)*(ncGramMatrix N 2 1-ncGramMatrix N 1 2)=0:=by linear_combination (-1/20:ℂ)*E1
 have Z:ncGramMatrix N 2 1=ncGramMatrix N 1 2:=sub_eq_zero.mp ((mul_eq_zero.mp Y).resolve_left hn)
 rw [Z] at E2
 have W:ncGramMatrix N 2 0=ncGramMatrix N 0 2:=by linear_combination (1/4:ℂ)*E2
 exact ⟨X,Z,W⟩
theorem actual_ncGram_scaled_entries(hN:0<N):
 let n:ℂ:=N; let G:=ncGramMatrix N;let a:=G 0 0;let D:=3*n^2+13
 D*G 0 1= -25*n*a ∧ n*D*G 0 2= -(6*n^2+1)*a ∧
 2*D*G 1 1=(35*n^2+60)*a ∧ D*G 1 2=5*(n^2+1)*a ∧ 2*n^2*D*G 2 2=(3*n^4+2)*a:=by
 dsimp only
 obtain ⟨X,Y,Z⟩:=actual_ncGram_sym hN
 have A1:=ncGramM2_entry hN 0 1
 have A2:=ncGramM2_entry hN 0 2
 have A3:=ncGramM2_entry hN 1 2
 have B1:=ncGramM4_entry hN 0 1
 have B2:=ncGramM4_entry hN 0 2
 norm_num [ncLongM2,ncLongM4,Fin.sum_univ_three] at A1 A2 A3 B1 B2
 simp only [X,Y,Z] at A1 A2 A3 B1 B2
 apply ncMetricEliminate (N:ℂ) (ncGramMatrix N 0 0) (ncGramMatrix N 0 1) (ncGramMatrix N 0 2) (ncGramMatrix N 1 1) (ncGramMatrix N 1 2) (ncGramMatrix N 2 2) (by exact_mod_cast hN.ne')
 · linear_combination (1/4:ℂ)*A1
 · linear_combination (1/4:ℂ)*A2
 · linear_combination (1/4:ℂ)*A3
 · linear_combination (-1/4:ℂ)*B1
 · linear_combination (-1/8:ℂ)*B2
#print axioms actual_ncGram_sym
#print axioms actual_ncGram_scaled_entries
end AdS5CFT4.Protected.TwoLoopBPS
