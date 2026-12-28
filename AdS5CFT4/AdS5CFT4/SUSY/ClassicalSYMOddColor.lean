import AdS5CFT4.SUSY.ClassicalSYMBilinear
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Genuine finite-color Grassmann-odd entries in exterior algebra.
The color pairing of two odd matrices is *antisymmetric* under trace
swap, unlike the bosonic matrix trace. Covariant derivative's
commutator with an even gauge field preserves the pairing in the
actual noncommutative matrix algebra. This is the sign needed for
the gaugino kinetic term and its Yukawa reduction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
variable {R:Type*}[CommRing R]{V:Type*}[AddCommGroup V][Module R V]{N:ℕ}
abbrev Grass(R V:Type*)[CommRing R][AddCommGroup V][Module R V]:=ExteriorAlgebra R V
abbrev OddColor(N:ℕ)(V:Type*):=Matrix (Fin N) (Fin N) V
abbrev EvenColor(N:ℕ)(R:Type*):=Matrix (Fin N) (Fin N) R

def oddEmbed(X:OddColor N V):Matrix (Fin N) (Fin N) (Grass R V):=
 fun i j=>ExteriorAlgebra.ι R (X i j)
def evenEmbed(B:EvenColor N R):Matrix (Fin N) (Fin N) (Grass R V):=
 B.map (algebraMap R (Grass R V))
lemma oddEmbed_add(X Y:OddColor N V):
 oddEmbed (R:=R) (X+Y)=oddEmbed X+oddEmbed Y:=by ext i j;simp [oddEmbed]
lemma oddEmbed_smul(c:R)(X:OddColor N V):
 oddEmbed (R:=R) (c • X)=c • oddEmbed X:=by ext i j;simp [oddEmbed]
lemma oddEmbed_sub(X Y:OddColor N V):
 oddEmbed (R:=R) (X-Y)=oddEmbed X-oddEmbed Y:=by ext i j;simp [oddEmbed]

def oddTrace(X Y:OddColor N V):Grass R V:=Matrix.trace (oddEmbed X*oddEmbed Y)
lemma oddTrace_add_left(X Y Z:OddColor N V):oddTrace (R:=R) (X+Y) Z=oddTrace X Z+oddTrace Y Z:=by
 simp [oddTrace,oddEmbed_add,add_mul,Matrix.trace_add]
lemma oddTrace_add_right(X Y Z:OddColor N V):oddTrace (R:=R) X (Y+Z)=oddTrace X Y+oddTrace X Z:=by
 simp [oddTrace,oddEmbed_add,mul_add,Matrix.trace_add]
lemma oddTrace_smul_left(c:R)(X Y:OddColor N V):oddTrace (R:=R) (c • X) Y=c • oddTrace X Y:=by
 simp [oddTrace,oddEmbed_smul,Matrix.smul_mul,Matrix.trace_smul]
lemma oddTrace_smul_right(c:R)(X Y:OddColor N V):oddTrace (R:=R) X (c • Y)=c • oddTrace X Y:=by
 simp [oddTrace,oddEmbed_smul,Matrix.mul_smul,Matrix.trace_smul]

theorem oddTrace_swap(X Y:OddColor N V):oddTrace (R:=R) X Y= -oddTrace Y X:=by
 unfold oddTrace
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
 rw [←Finset.sum_neg_distrib,Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=R) (X j i) (Y i j))

def leftOdd(B:EvenColor N R)(X:OddColor N V):OddColor N V:=
 fun i j=>∑k:Fin N,B i k • X k j
def rightOdd(X:OddColor N V)(B:EvenColor N R):OddColor N V:=
 fun i j=>∑k:Fin N,B k j • X i k
def oddComm(B:EvenColor N R)(X:OddColor N V):OddColor N V:=leftOdd B X-rightOdd X B

lemma leftOdd_true(B:EvenColor N R)(X:OddColor N V):
 oddEmbed (leftOdd B X)=evenEmbed B*oddEmbed X:=by
 ext i j
 simp [oddEmbed,leftOdd,evenEmbed,Matrix.mul_apply,map_sum,map_smul,Algebra.smul_def]
lemma rightOdd_true(B:EvenColor N R)(X:OddColor N V):
 oddEmbed (rightOdd X B)=oddEmbed X*evenEmbed B:=by
 ext i j
 simp only [rightOdd,oddEmbed,Matrix.mul_apply,evenEmbed,Matrix.map_apply,map_sum,map_smul,Algebra.smul_def]
 apply Finset.sum_congr rfl
 intro k hk
 exact Algebra.commutes (B k j) (ExteriorAlgebra.ι R (X i k))
theorem oddComm_true(B:EvenColor N R)(X:OddColor N V):
 oddEmbed (oddComm B X)=evenEmbed B*oddEmbed X-oddEmbed X*evenEmbed B:=by
 rw [oddComm,oddEmbed_sub,leftOdd_true,rightOdd_true]
lemma even_trace_cycle(B:EvenColor N R)(A:Matrix (Fin N) (Fin N) (Grass R V)):
 Matrix.trace (evenEmbed B*A)=Matrix.trace (A*evenEmbed B):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,evenEmbed,Matrix.map_apply]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi
 apply Finset.sum_congr rfl
 intro j hj
 exact Algebra.commutes (B j i) (A i j)

theorem covOdd_pair_cancel(B:EvenColor N R)(X Y:OddColor N V):
 oddTrace (R:=R) (oddComm B X) Y+oddTrace X (oddComm B Y)=0:=by
 unfold oddTrace
 rw [oddComm_true,oddComm_true]
 simp only [sub_mul,mul_sub,Matrix.trace_sub,mul_assoc]
 rw [even_trace_cycle]
 simp only [mul_assoc]
 abel

lemma oddComm_add(B:EvenColor N R)(X Y:OddColor N V):
 oddComm B (X+Y)=oddComm B X+oddComm B Y:=by
 ext i j
 simp [oddComm,leftOdd,rightOdd,smul_add,Finset.sum_add_distrib,add_sub_add_comm]
lemma oddComm_smul(c:R)(B:EvenColor N R)(X:OddColor N V):
 oddComm B (c • X)=c • oddComm B X:=by
 ext i j
 simp [oddComm,leftOdd,rightOdd,Finset.smul_sum,smul_sub,smul_smul,mul_comm]

#print axioms oddTrace_swap
#print axioms oddComm_true
#print axioms covOdd_pair_cancel
end AdS5CFT4.SUSY.ClassicalSYM
