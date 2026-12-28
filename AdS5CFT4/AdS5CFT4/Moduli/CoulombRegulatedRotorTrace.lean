import AdS5CFT4.Moduli.CoulombRegulatedCubicSymmetry
import AdS5CFT4.Moduli.CoulombRegulatedSpinKernel
/-! Actual normalized vector and positive Weyl rotation generators.
Their quadratic indices differ by two. The symmetric triple traces
both vanish, with the chiral statement obtained from the true
charge intertwiner rather than a representation-table assumption. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
def jV(i j:I10):Matrix I10 I10 ℂ:=eV i j-eV j i
def jF(i j:I10):M16:=(1/4:ℂ) • (plusPair i j-plusPair j i)
lemma δ_comm(i j:I10):δ i j=δ j i:=by simp [δ,eq_comm]
lemma jV_swap(i j:I10):jV j i= -jV i j:=by unfold jV;abel
lemma jF_swap(i j:I10):jF j i= -jF i j:=by unfold jF;rw [←smul_neg];rw [show plusPair j i-plusPair i j= -(plusPair i j-plusPair j i) by abel]
lemma jV_diag(i:I10):jV i i=0:=sub_self _
lemma jF_diag(i:I10):jF i i=0:=by simp [jF]
lemma jF_true{i j:I10}(h:i≠j):jF i j=(1/2:ℂ) • plusPair i j:=by
 unfold jF
 rw [plus_reverse h,sub_neg_eq_add,←two_smul ℂ,smul_smul]
 rw [show (1/4:ℂ)*2=1/2 by norm_num]
lemma vector_transpose(i j:I10):(jV i j)ᵀ= -jV i j:=by
 unfold jV eV
 rw [Matrix.transpose_sub,Matrix.transpose_single,Matrix.transpose_single,neg_sub]
theorem rotor_trace_two(i j k l:I10):
 (jF i j*jF k l).trace=2*(jV i j*jV k l).trace:=by
 unfold jV jF
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul,
  sub_mul,mul_sub,Matrix.trace_sub,true_chiral_four,trace_eV_pair,δ_comm]
 ring
lemma vector_symmetric_three(i j k l m n:I10):
 (jV i j*jV k l*jV m n).trace+(jV i j*jV m n*jV k l).trace=0:=by
 apply trace_reverse_with_intertwiner _ _ _ 1 1 (one_mul _) (one_mul _)
 all_goals simp [vector_transpose]
lemma fermion_symmetric_three(i j k l m n:I10):
 (jF i j*jF k l*jF m n).trace+(jF i j*jF m n*jF k l).trace=0:=by
 by_cases ij:i=j
 · subst j;simp [jF_diag]
 by_cases kl:k=l
 · subst l;simp [jF_diag]
 by_cases mn:m=n
 · subst n;simp [jF_diag]
 simp only [jF_true ij,jF_true kl,jF_true mn,smul_mul_assoc,mul_smul_comm,
   smul_smul,Matrix.trace_smul,smul_eq_mul]
 have E:=actual_chiral_three_antisymmetric i j k l m n ij kl mn
 linear_combination E/8
#print axioms rotor_trace_two
#print axioms vector_symmetric_three
#print axioms fermion_symmetric_three
end AdS5CFT4.Moduli.RegulatedW
