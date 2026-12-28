import AdS5CFT4.SUSY.ClassicalSYMOddColor

/-! Actual color-and-spin fermion pairing in degree two of a
Grassmann exterior algebra, with arbitrary finite color.
The symmetric measured CΓ coefficient combines with the
antisymmetric odd color trace, giving the exact opposite sign
from the classical scalar kinetic pairing. Matrix Dirac
composition is genuinely the spin matrix product. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin
variable {R:Type*}[CommRing R]{V:Type*}[AddCommGroup V][Module R V]{N:ℕ}
abbrev OddSpin(N:ℕ)(V:Type*):=S32→OddColor N V
abbrev SpinMat(R:Type*):=Matrix S32 S32 R

@[simp] lemma oddEmbed_zero:oddEmbed (R:=R) (0:OddColor N V)=0:=by
 ext i j
 change ExteriorAlgebra.ι R (0:V)=0
 exact map_zero _
@[simp] lemma oddTrace_zero_right(X:OddColor N V):oddTrace (R:=R) X 0=0:=by simp [oddTrace]
@[simp] lemma oddTrace_zero_left(X:OddColor N V):oddTrace (R:=R) 0 X=0:=by simp [oddTrace]

def spinPair(A:SpinMat R)(X Y:OddSpin N V):Grass R V:=
 ∑s:S32,∑t:S32,A s t • oddTrace (R:=R) (X s) (Y t)

lemma spinPair_add_left(A:SpinMat R)(X Y Z:OddSpin N V):
 spinPair A (X+Y) Z=spinPair A X Z+spinPair A Y Z:=by
 simp [spinPair,Pi.add_apply,oddTrace_add_left,smul_add,Finset.sum_add_distrib]
lemma spinPair_add_right(A:SpinMat R)(X Y Z:OddSpin N V):
 spinPair A X (Y+Z)=spinPair A X Y+spinPair A X Z:=by
 simp [spinPair,Pi.add_apply,oddTrace_add_right,smul_add,Finset.sum_add_distrib]
lemma spinPair_smul_left(c:R)(A:SpinMat R)(X Y:OddSpin N V):
 spinPair A (c • X) Y=c • spinPair A X Y:=by
 simp [spinPair,Pi.smul_apply,oddTrace_smul_left,Finset.smul_sum,smul_smul,mul_comm]
lemma spinPair_smul_right(c:R)(A:SpinMat R)(X Y:OddSpin N V):
 spinPair A X (c • Y)=c • spinPair A X Y:=by
 simp [spinPair,Pi.smul_apply,oddTrace_smul_right,Finset.smul_sum,smul_smul,mul_comm]
lemma spinPair_swap(A:SpinMat R)(X Y:OddSpin N V):
 spinPair A Y X= -spinPair Aᵀ X Y:=by
 unfold spinPair
 rw [Finset.sum_comm,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro s hs
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro t ht
 rw [Matrix.transpose_apply,oddTrace_swap (R:=R) (Y t) (X s),smul_neg]

def spinAct(A:SpinMat R)(X:OddSpin N V):OddSpin N V:=fun s=>∑t:S32,A s t • X t
def traceRight(X:OddColor N V):OddColor N V→+Grass R V where
 toFun Y:=oddTrace X Y
 map_add' Y Z:=oddTrace_add_right X Y Z
 map_zero':=by simp [oddTrace,oddEmbed]
lemma oddTrace_sum_right{K:Type*}(s:Finset K)(X:OddColor N V)(f:K→OddColor N V):
 oddTrace (R:=R) X (∑k∈s,f k)=∑k∈s,oddTrace (R:=R) X (f k):=
 map_sum (traceRight X) f s

theorem spinPair_comp(A G:SpinMat R)(X Y:OddSpin N V):
 spinPair A X (spinAct G Y)=spinPair (A*G) X Y:=by
 unfold spinPair spinAct
 simp only [oddTrace_sum_right,oddTrace_smul_right,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
 apply Finset.sum_congr rfl
 intro s hs
 rw [Finset.sum_comm]

def adjointOdd(B:EvenColor N R)(X:OddSpin N V):OddSpin N V:=fun s=>oddComm B (X s)
lemma adjoint_add(B:EvenColor N R)(X Y:OddSpin N V):
 adjointOdd B (X+Y)=adjointOdd B X+adjointOdd B Y:=by funext s;exact oddComm_add B (X s) (Y s)
lemma adjoint_smul(B:EvenColor N R)(c:R)(X:OddSpin N V):
 adjointOdd B (c • X)=c • adjointOdd B X:=by funext s;exact oddComm_smul c B (X s)

theorem spin_adj_cancel(A:SpinMat R)(B:EvenColor N R)(X Y:OddSpin N V):
 spinPair A (adjointOdd B X) Y+spinPair A X (adjointOdd B Y)=0:=by
 unfold spinPair adjointOdd
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_eq_zero
 intro s hs
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_eq_zero
 intro t ht
 rw [←smul_add,covOdd_pair_cancel,smul_zero]

variable [Algebra ℂ R]
def spinCharge(R:Type*)[CommRing R][Algebra ℂ R]:SpinMat R:=chargeC.map (algebraMap ℂ R)
def spinGamma(R:Type*)[CommRing R][Algebra ℂ R](i:I10):SpinMat R:=(g10 i).map (algebraMap ℂ R)
def kineticCoeff(R:Type*)[CommRing R][Algebra ℂ R](i:I10):SpinMat R:=(chargeC*g10 i).map (algebraMap ℂ R)
lemma kinetic_symm(i:I10):(kineticCoeff R i)ᵀ=kineticCoeff R i:=by
 ext s t
 exact congrArg (algebraMap ℂ R) (congrFun (congrFun (single_symm i) s) t)
lemma kinetic_comp(i:I10):spinCharge R*spinGamma R i=kineticCoeff R i:=by
 unfold spinCharge spinGamma kineticCoeff
 rw [Matrix.map_mul]

def kineticPair(i:I10)(X Y:OddSpin N V):Grass R V:=spinPair (kineticCoeff R i) X Y
theorem kinetic_antisymmetric(i:I10)(X Y:OddSpin N V):
 kineticPair (R:=R) i Y X= -kineticPair i X Y:=by
 unfold kineticPair
 rw [spinPair_swap,kinetic_symm]
theorem actual_dirac_pair(i:I10)(X Y:OddSpin N V):
 kineticPair (R:=R) i X Y=spinPair (spinCharge R) X (spinAct (spinGamma R i) Y):=by
 rw [spinPair_comp,kinetic_comp]
 rfl

#print axioms spinPair_swap
#print axioms spinPair_comp
#print axioms kinetic_antisymmetric
#print axioms actual_dirac_pair
end AdS5CFT4.SUSY.ClassicalSYM
