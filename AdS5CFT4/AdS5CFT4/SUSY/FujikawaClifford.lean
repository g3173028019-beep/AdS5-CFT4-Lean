import AdS5CFT4.Localization.BPSTWeylSpin
import Mathlib.Tactic.Module
/-! Four-dimensional Euclidean chiral heat trace. Use the
previously verified true Weyl σ=(iσ_1,iσ_2,iσ_3,1), its
Hermitian adjoint, and the resulting four-component gamma
matrices; no assigned spin degeneracies. For orientation
0123 choose chirality −Γ0Γ1Γ2Γ3 (upper Weyl block positive).
D=∂+iA and [D_i,D_j]=iF_ij; a constant field has F01=B,F23=C.
The Dirac heat generator spin part is B(iΓ0Γ1)+C(iΓ2Γ3).
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.Fujikawa
open AdS5CFT4.Localization.BPSTWeylSpin
abbrev SpinIx:=Fin 2⊕Fin 2
abbrev SMat:=Matrix SpinIx SpinIx ℂ
def gamma(i:Fin 4):SMat:=Matrix.fromBlocks 0 (sig i) (bar i) 0
lemma actual_clifford(i j:Fin 4):
 gamma i*gamma j+gamma j*gamma i=if i=j then (2:ℂ) • (1:SMat) else 0:=by
 fin_cases i <;>fin_cases j <;>
 simp [gamma,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_smul,
  Matrix.fromBlocks_one,Matrix.fromBlocks_zero,bar,sig] <;>
 ext k l <;>rcases k with k|k <;>rcases l with l|l <;>fin_cases k <;>fin_cases l <;>
 norm_num [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,
   Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I]
def sign2(i:Fin 2):ℝ:=![ -1,1] i
def signL:SpinIx→ℝ:=Sum.elim sign2 sign2
def signR:SpinIx→ℝ:=Sum.elim sign2 (fun i=> -sign2 i)
def labelChir:SpinIx→ℝ:=Sum.elim (fun _=>1) (fun _=> -1)
def planeL:SMat:=Complex.I • (gamma 0*gamma 1)
def planeR:SMat:=Complex.I • (gamma 2*gamma 3)
def chiral:SMat:= -(gamma 0*gamma 1*gamma 2*gamma 3)
theorem true_planeL:
 planeL=Matrix.diagonal (fun i=>(signL i:ℂ)):=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [planeL,gamma,Matrix.fromBlocks_multiply,Matrix.diagonal_apply,Matrix.smul_apply,
   signL,sign2,bar,sig,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
theorem true_planeR:
 planeR=Matrix.diagonal (fun i=>(signR i:ℂ)):=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [planeR,gamma,Matrix.fromBlocks_multiply,Matrix.diagonal_apply,Matrix.smul_apply,
   signR,sign2,bar,sig,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I,Matrix.one_apply]
theorem actual_chiral_product:chiral=planeL*planeR:=by
 unfold chiral planeL planeR
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
 simp [mul_assoc]
theorem true_chiral:chiral=Matrix.diagonal (fun i=>(labelChir i:ℂ)):=by
 rw [actual_chiral_product,true_planeL,true_planeR,Matrix.diagonal_mul_diagonal]
 congr 1
 funext i;rcases i with i|i <;>fin_cases i <;>norm_num [labelChir,signL,signR,sign2]
def spinGen(B C:ℝ):SMat:=(B:ℂ) • planeL+(C:ℂ) • planeR
def spinEigen(B C:ℝ)(i:SpinIx):ℝ:=B*signL i+C*signR i
theorem true_spin_generator(B C:ℝ):
 spinGen B C=Matrix.diagonal (fun i=>(spinEigen B C i:ℂ)):=by
 rw [spinGen,true_planeL,true_planeR]
 ext i j
 by_cases h:i=j <;>simp [Matrix.diagonal_apply,spinEigen,h]
#print axioms actual_clifford
#print axioms true_planeL
#print axioms true_planeR
#print axioms true_chiral
#print axioms true_spin_generator
end AdS5CFT4.SUSY.Fujikawa
