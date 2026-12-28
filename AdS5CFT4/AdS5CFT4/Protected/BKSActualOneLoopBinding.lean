import AdS5CFT4.Protected.BKSActualDerivativeRead
import AdS5CFT4.Protected.FiniteColorScalarHolomorphicBinding
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow scalarPairGen scalarPairTerm actual_scalar_ordered_pair_sum scalar_pair_term_diag scalar_pair_term_swap)
open scoped Classical BigOperators
variable {K N:ℕ}
lemma bks_br_center_right(B:Mat N (Poly K N))(a:Fin K):br B (S a)=br B (Z a):=by
 unfold S br;rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul];abel
lemma bks_br_center(a b:Fin K):br (S (N:=N) a) (S b)=br (Z a) (Z b):=by
 rw [bks_br_center_right]
 have T:br (S (N:=N) a) (Z b)= -br (Z b) (S a):=by unfold br;abel
 rw [T,bks_br_center_right]
 unfold br;abel
lemma bks_gen_read(a b:Fin K)(i j:Fin N):br (S a) (S b) i j=scalarPairGen a b (i,j):=by
 rw [bks_br_center]
 simp [br,Z,Matrix.sub_apply,Matrix.mul_apply,scalarPairGen,sum_sub_distrib]
theorem actual_BKS_pair_D2(a b:Fin K)(F:Poly K N):D2 a b F=2*scalarPairTerm a b F:=by
 rw [D2,actual_U2_lowRead,actual_bks_lowRead,Matrix.mul_neg,Matrix.trace_neg]
 have T:trace (br (S a) (S b)*Matrix.transpose (fun i j:Fin N=>scalarPairLow a b (i,j) F :Mat N (Poly K N)))=scalarPairTerm a b F:=by
   unfold scalarPairTerm;rw [Fintype.sum_prod_type]
   simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,bks_gen_read]
   rfl
 rw [T];ring
theorem actual_BKS_D2_H(F:Poly 2 N):D2 0 1 F=2*AdS5CFT4.Perturbative.HolomorphicFterm.H F:=by
 rw [actual_BKS_pair_D2]
 have T:=actual_scalar_ordered_pair_sum F
 simp only [Fin.sum_univ_two,scalar_pair_term_diag,scalar_pair_term_swap (0:Fin 2) 1 F,zero_add,add_zero] at T
 simpa only [←two_mul] using T
theorem actual_D2_kernel_low(F:Poly 2 N)(h:D2 0 1 F=0):bksLowRead 0 1 F=0:=by
 rw [actual_BKS_D2_H] at h
 have H:AdS5CFT4.Perturbative.HolomorphicFterm.H F=0:=(mul_eq_zero.mp h).resolve_left (by norm_num)
 have L:= (AdS5CFT4.Perturbative.HolomorphicFterm.actual_kernel F).mp H
 have E(i j:Fin N):scalarPairLow 0 1 (i,j) F=0:=L (⟨(0,1),by decide⟩,i,j)
 rw [actual_bks_lowRead];ext i j;simp [E] <;> rfl
#print axioms actual_BKS_pair_D2
#print axioms actual_BKS_D2_H
#print axioms actual_D2_kernel_low
end AdS5CFT4.Protected.TwoLoopBPS
