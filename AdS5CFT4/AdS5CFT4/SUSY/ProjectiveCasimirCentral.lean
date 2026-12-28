import AdS5CFT4.SUSY.ProjectiveCasimirBracket

/-! Central on every representation of the genuine projective
superalgebra, by explicit cancellation of the matrix-unit sums.
No representation of outer gl(4|4) or embedding into it is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open Matrix BigOperators SharedGrading
variable {V:Type*}[AddCommGroup V][Module ℂ V]
abbrev End(V:Type*)[AddCommGroup V][Module ℂ V]:=Module.End ℂ V
structure FullRep(V:Type*)[AddCommGroup V][Module ℂ V] extends Rep V where
 fullLaw:∀a k i j:I,
  op (superBracket (unitParity a k) (unitParity i j) (T a k) (T i j))=
  superBracket (unitParity a k) (unitParity i j) (op (T a k)) (op (T i j))
variable (R:FullRep V)
def A(i j:I):End V:=R.op (T i j)
lemma A_sum:∑i:I,A R i i=0:=by
 simp_rw [A,T_same,←map_sum,sum_D,R.center]

lemma actual_casimir:
 casimir R.toRep=∑i:I,∑j:I,sign j • (A R i j*A R j i):=by
 unfold casimir
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 by_cases h:i=j
 · subst j;simp [A,T_same,quadTerm]
 · simp [A,quadTerm,h,T_other i j h,T_other j i (Ne.symm h)]

lemma op_bracket(a k i j:I):
 superBracket (unitParity a k) (unitParity i j) (A R a k) (A R i j)=
 delta k i • A R a j-(eps a k i j*delta j a) • A R i k+
 (b i j*gap a k) • A R a k-(b a k*gap i j) • A R i j:=by
 unfold A;rw [←R.fullLaw,projected_bracket];simp

lemma graded_leibniz(a k i j:I)(X Y Z:End V):
 X*(Y*Z)-(Y*Z)*X=
 superBracket (unitParity a k) (unitParity i j) X Y * Z+
 eps a k i j • (Y*superBracket (unitParity a k) (unitParity j i) X Z):=by
 have H:unitParity j i=unitParity i j:=by unfold unitParity;cases odd i <;>cases odd j <;>rfl
 rw [H]
 unfold eps superBracket
 cases unitParity a k <;>cases unitParity i j <;>simp [Bool.and,one_smul,neg_smul] <;>noncomm_ring

def rawA(a k i j:I):End V:=(delta k i*sign j) • (A R a j*A R j i)
def rawB(a k i j:I):End V:=(eps a k i j*delta j a*sign j) • (A R i k*A R j i)
def rawC(a k i j:I):End V:=(eps a k i j*delta k j*sign j) • (A R i j*A R a i)
def rawD(a k i j:I):End V:=(delta i a*sign j) • (A R i j*A R j k)
def fixL(a k i j:I):End V:=(b i j*gap a k*sign j) • (A R a k*A R j i)
def fixR(a k i j:I):End V:=(eps a k i j*b j i*gap a k*sign j) • (A R i j*A R a k)
def extL(a k i j:I):End V:=(b a k*gap i j*sign j) • (A R i j*A R j i)
def extR(a k i j:I):End V:=(eps a k i j*b a k*gap j i*sign j) • (A R i j*A R j i)

lemma eps_b(a k i j:I):eps a k i j*b a k=b a k:=by
 by_cases h:a=k
 · subst k;rw [eps_left_diag,one_mul]
 · simp [b,h]
lemma ext_cancel(a k i j:I):extL R a k i j+extR R a k i j=0:=by
 unfold extL extR;rw [eps_b]
 unfold gap;module

lemma term_difference(a k i j:I):
 A R a k*(sign j • (A R i j*A R j i))-
 (sign j • (A R i j*A R j i))*A R a k=
 rawA R a k i j-rawB R a k i j+rawC R a k i j-rawD R a k i j+
 fixL R a k i j+fixR R a k i j:=by
 rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,←smul_sub,graded_leibniz,op_bracket,op_bracket]
 rw [eps_reverse a k i j]
 unfold rawA rawB rawC rawD fixL fixR
 -- simplify distributivity and the two grading squares
 simp only [add_mul,sub_mul,mul_add,mul_sub,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
   smul_add,smul_sub,smul_smul]
 have H:eps a k i j*eps a k i j=1:=eps_sq a k i j
 -- expose both projection-outer shifts and reverse gap
 rw [show eps a k i j * (eps a k i j * delta i a)=delta i a by rw [←mul_assoc,H,one_mul]]
 rw [show eps a k i j * (b a k * gap j i)=b a k*gap j i by rw [←mul_assoc,eps_b]]
 unfold gap
 module

lemma raw_A_sum(a k:I):
 (∑i:I,∑j:I,rawA R a k i j)=∑j:I,sign j • (A R a j*A R j k):=by
 rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
 unfold rawA
 simp_rw [delta,ite_mul,one_mul,zero_mul,ite_smul,zero_smul]
 simp
lemma raw_D_sum(a k:I):
 (∑i:I,∑j:I,rawD R a k i j)=∑j:I,sign j • (A R a j*A R j k):=by
 rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
 unfold rawD
 simp_rw [delta,ite_mul,one_mul,zero_mul,ite_smul,zero_smul]
 simp
lemma raw_B_sum(a k:I):
 (∑i:I,∑j:I,rawB R a k i j)=
 ∑i:I,(eps a k i a*sign a) • (A R i k*A R a i):=by
 apply Finset.sum_congr rfl;intro i _
 unfold rawB
 simp_rw [delta,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,ite_smul,zero_smul]
 simp
lemma raw_C_sum(a k:I):
 (∑i:I,∑j:I,rawC R a k i j)=
 ∑i:I,(eps a k i k*sign k) • (A R i k*A R a i):=by
 apply Finset.sum_congr rfl;intro i _
 unfold rawC
 simp_rw [delta,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,ite_smul,zero_smul]
 simp
lemma raw_BC(a k:I): (∑i:I,∑j:I,rawB R a k i j)=∑i:I,∑j:I,rawC R a k i j:=by
 rw [raw_B_sum,raw_C_sum]
 apply Finset.sum_congr rfl;intro i _
 congr 1
 rw [mul_comm (eps a k i a),mul_comm (eps a k i k),eps_cancel]

lemma fixL_sum(a k:I): (∑i:I,∑j:I,fixL R a k i j)=0:=by
 have E(i:I):(∑j:I,fixL R a k i j)=(gap a k/4) • (A R a k*A R i i):=by
  unfold fixL b
  simp_rw [ite_mul,zero_mul,ite_smul,zero_smul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  calc
   sign i/4*gap a k*sign i=(sign i*sign i)*(gap a k/4):=by ring
   _=_:=by rw [sign_sq,one_mul]
 simp_rw [E,←Finset.smul_sum,←Finset.mul_sum,A_sum,mul_zero,smul_zero]

lemma fixR_sum(a k:I): (∑i:I,∑j:I,fixR R a k i j)=0:=by
 have E(i:I):(∑j:I,fixR R a k i j)=(gap a k/4) • (A R i i*A R a k):=by
  unfold fixR b
  simp_rw [mul_ite,ite_mul,mul_zero,zero_mul,ite_smul,zero_smul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,eps_right_diag,one_mul]
  congr 1
  calc
   sign i/4*gap a k*sign i=(sign i*sign i)*(gap a k/4):=by ring
   _=_:=by rw [sign_sq,one_mul]
 simp_rw [E,←Finset.smul_sum,←Finset.sum_mul,A_sum,zero_mul,smul_zero]

theorem central_on_units(a k:I):A R a k*casimir R.toRep=casimir R.toRep*A R a k:=by
 apply sub_eq_zero.mp
 rw [actual_casimir]
 simp_rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,term_difference]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
 rw [raw_A_sum,raw_D_sum,raw_BC,fixL_sum,fixR_sum]
 abel
#print axioms central_on_units
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
