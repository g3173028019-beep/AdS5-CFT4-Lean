import AdS5CFT4.SUSY.ClassicalSYMBilinear

/-! The derivative part of the classical SYM boson-to-fermion
variation: an actual covariant curvature jet has the antisymmetry
and cyclic Bianchi relation, hence its Clifford triple contraction
reduces to exactly twice the Yang–Mills divergence. This is the
spin-matrix algebra only; the true reduced curvature chart supplies
the two hypotheses separately. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWBianchi
open IIBSpin ClassicalSYM

lemma cycle_right_generic{A:Type*}[Ring A][Algebra ℂ A](a b c:A)(x y:ℂ)
 (hca:c*a=(2*x) • (1:A)-a*c)(hcb:c*b=(2*y) • (1:A)-b*c):
 c*a*b=a*b*c-(2*y) • a+(2*x) • b:=by
 rw [hca,sub_mul,smul_mul_assoc,one_mul,mul_assoc,hcb,mul_sub,mul_smul_comm,mul_one]
 simp only [mul_assoc]
 abel
lemma cycle_left_generic{A:Type*}[Ring A][Algebra ℂ A](a b c:A)(x y:ℂ)
 (hca:c*a=(2*x) • (1:A)-a*c)(hba:b*a=(2*y) • (1:A)-a*b):
 b*c*a=a*b*c-(2*y) • c+(2*x) • b:=by
 rw [mul_assoc,hca,mul_sub,mul_smul_comm,mul_one,←mul_assoc,hba,sub_mul,smul_mul_assoc,one_mul]
 abel
lemma right_cycle(i j k:I10):
 g10 k*g10 i*g10 j=g10 i*g10 j*g10 k-(2*metric k j) • g10 i+(2*metric k i) • g10 j:=
 cycle_right_generic _ _ _ _ _ (eq_sub_of_add_eq (metric_cliff k i)) (eq_sub_of_add_eq (metric_cliff k j))
lemma left_cycle(i j k:I10):
 g10 j*g10 k*g10 i=g10 i*g10 j*g10 k-(2*metric j i) • g10 k+(2*metric k i) • g10 j:=
 cycle_left_generic _ _ _ _ _ (eq_sub_of_add_eq (metric_cliff k i)) (eq_sub_of_add_eq (metric_cliff j i))
lemma metric_symm(i j:I10):metric i j=metric j i:=by
 by_cases h:i=j
 · subst j;simp
 · simp [metric,h,Ne.symm h]
lemma merge_cycles{W:Type*}[AddCommGroup W][Module ℂ W](X a b c:W)(x y z:ℂ):
 X+(X-(2*x) • a+(2*y) • b)+(X-(2*z) • c+(2*y) • b)=
 (3:ℂ) • X-(2*x) • a-(2*z) • c+(4*y) • b:=by module
theorem cyclic_gamma(i j k:I10):
 g10 i*g10 j*g10 k+g10 k*g10 i*g10 j+g10 j*g10 k*g10 i=
 (3:ℂ) • (g10 i*g10 j*g10 k)-(2*metric j k) • g10 i-(2*metric i j) • g10 k+
 (4*metric i k) • g10 j:=by
 rw [right_cycle i j k,left_cycle i j k,metric_symm k j,metric_symm k i,metric_symm j i]
 exact merge_cycles _ _ _ _ _ _ _

section Permutation
variable {α:Type*}[Fintype α]{A:Type*}[AddCommMonoid A]
lemma sum_rotate(f:α→α→α→A):
 (∑i:α,∑j:α,∑k:α,f j k i)=∑i:α,∑j:α,∑k:α,f i j k:=by
 conv_lhs=>rw [Finset.sum_comm];enter [2,j];rw [Finset.sum_comm]
lemma sum_rotate2(f:α→α→α→A):
 (∑i:α,∑j:α,∑k:α,f k i j)=∑i:α,∑j:α,∑k:α,f i j k:=by
 conv_lhs=>enter [2,i];rw [Finset.sum_comm]
 conv_lhs=>rw [Finset.sum_comm]
end Permutation

abbrev Jet(X:Type*):=I10→I10→I10→X
def raw(T:Jet ℂ):M32:=∑i:I10,∑j:I10,∑k:I10,T i j k • (g10 i*g10 j*g10 k)
def divergence(T:Jet ℂ):M32:=∑i:I10,∑k:I10,(sig10 i*T i i k) • g10 k
lemma bianchi_cyclic(T:Jet ℂ)(h:∀i j k,T i j k+T j k i+T k i j=0):
 (∑i:I10,∑j:I10,∑k:I10,T i j k •
   (g10 i*g10 j*g10 k+g10 k*g10 i*g10 j+g10 j*g10 k*g10 i))=0:=by
 simp only [smul_add,Finset.sum_add_distrib]
 have A:(∑i:I10,∑j:I10,∑k:I10,T i j k • (g10 k*g10 i*g10 j))=
   ∑i:I10,∑j:I10,∑k:I10,T j k i • (g10 i*g10 j*g10 k):=by
  exact sum_rotate2 (fun i j k:I10=>T j k i • (g10 i*g10 j*g10 k))
 have B:(∑i:I10,∑j:I10,∑k:I10,T i j k • (g10 j*g10 k*g10 i))=
   ∑i:I10,∑j:I10,∑k:I10,T k i j • (g10 i*g10 j*g10 k):=by
  exact sum_rotate (fun i j k:I10=>T k i j • (g10 i*g10 j*g10 k))
 rw [A,B,←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib,←add_smul,h,zero_smul]
 simp
lemma metric_diag(T:Jet ℂ)(h:∀i j,T i j j=0):
 (∑i:I10,∑j:I10,∑k:I10,(T i j k*metric j k) • g10 i)=0:=by
 unfold metric
 simp_rw [mul_ite,mul_zero,ite_smul,zero_smul]
 simp [h]
lemma metric_div(T:Jet ℂ):
 (∑i:I10,∑j:I10,∑k:I10,(T i j k*metric i j) • g10 k)=divergence T:=by
 unfold metric divergence
 simp_rw [mul_ite,mul_zero,ite_smul,zero_smul]
 apply Finset.sum_congr rfl
 intro i hi
 rw [Finset.sum_comm]
 simp [mul_comm]
lemma metric_swap(T:Jet ℂ)(h:∀i j k,T i k j= -T i j k):
 (∑i:I10,∑j:I10,∑k:I10,(T i j k*metric i k) • g10 j)= -divergence T:=by
 rw [←metric_div T,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 rw [Finset.sum_comm,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro j hj
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro k hk
 rw [h,neg_mul,neg_smul]

theorem actual_bianchi_contract(T:Jet ℂ)(sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0):raw T=(2:ℂ) • divergence T:=by
 have H:=bianchi_cyclic T cyc
 simp_rw [cyclic_gamma,smul_add,smul_sub,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
 have E:(∑i:I10,∑j:I10,∑k:I10,(T i j k*3) • (g10 i*g10 j*g10 k))=(3:ℂ) • raw T:=by
  unfold raw
  simp only [Finset.smul_sum,smul_smul,mul_comm]
 have A:(∑i:I10,∑j:I10,∑k:I10,(T i j k*(2*metric j k)) • g10 i)=
   (2:ℂ) • (∑i:I10,∑j:I10,∑k:I10,(T i j k*metric j k) • g10 i):=by
  simp only [Finset.smul_sum,smul_smul]
  simp [mul_comm,mul_left_comm]
 have B:(∑i:I10,∑j:I10,∑k:I10,(T i j k*(2*metric i j)) • g10 k)=(2:ℂ) • divergence T:=by
  rw [←metric_div T]
  simp only [Finset.smul_sum,smul_smul];simp [mul_comm,mul_left_comm]
 have C:(∑i:I10,∑j:I10,∑k:I10,(T i j k*(4*metric i k)) • g10 j)=
     (4:ℂ) • (-divergence T):=by
  rw [←metric_swap T sk]
  simp only [Finset.smul_sum,smul_smul];simp [mul_comm,mul_left_comm]
 rw [E,A,metric_diag T diag,smul_zero,sub_zero,B,C] at H
 have F:(3:ℂ) • (raw T-(2:ℂ) • divergence T)=0:=by
  calc
   _=(3:ℂ) • raw T-(2:ℂ) • divergence T+(4:ℂ) • (-divergence T):=by module
   _=0:=H
 exact sub_eq_zero.mp ((smul_eq_zero.mp F).resolve_left (by norm_num))

#print axioms cyclic_gamma
#print axioms actual_bianchi_contract
end AdS5CFT4.SUSY.MWBianchi
