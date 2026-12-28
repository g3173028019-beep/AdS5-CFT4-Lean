import AdS5CFT4.SUSY.ClassicalSYMFermionJet
import AdS5CFT4.SUSY.ClassicalSYMRealVelocity
import AdS5CFT4.SUSY.SchurMajoranaChiralGamma

/-! Read every finite-color Dirac Euler coefficient using an
independent exterior test generator, not a commuting test spinor.
The selected probes live in the positive complex Weyl half; the
Dirac residual is in the negative half. This gives nondegeneracy
of the local chiral Euler pairing at the coefficient level,
not a global variational existence theorem. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin
variable {R:Type*}[CommRing R][Algebra ℂ R]{K:Type*}{N:ℕ}

def extendOdd(X:OddColor N (CoeffOdd R K)):OddColor N (CoeffOdd R (Option K)):=
 fun i j o=>o.elim 0 (X i j)
def testColor(i j:Fin N):OddColor N (CoeffOdd R (Option K)):=
 fun a b o=>if a=i∧b=j then o.elim 1 (fun _=>0) else 0

lemma color_test_read(i j:Fin N)(k:K)(X:OddColor N (CoeffOdd R K)):
 read2 (R:=R) none (some k) (oddTrace (R:=R) (testColor i j) (extendOdd X))=X j i k:=by
 simp only [oddTrace,Matrix.trace,Matrix.diag,Matrix.mul_apply,map_sum,oddEmbed,read2_wedge,
  testColor,extendOdd,Option.elim_none,Option.elim_some,zero_mul,mul_zero,sub_zero]
 classical
 simp [ite_and,ite_mul]

def extendSpin(X:OddSpin N (CoeffOdd R K)):OddSpin N (CoeffOdd R (Option K)):=
 fun s=>extendOdd (X s)
def testSpin(s:S32)(i j:Fin N):OddSpin N (CoeffOdd R (Option K)):=
 fun t=>if t=s then testColor i j else 0

theorem read_spin_test(A:SpinMat R)(s:S32)(i j:Fin N)(k:K)(X:OddSpin N (CoeffOdd R K)):
 read2 (R:=R) none (some k) (spinPair A (testSpin s i j) (extendSpin X))=
 ∑t:S32,A s t*X t j i k:=by
 classical
 have H(t u:S32):read2 (R:=R) none (some k) (oddTrace (R:=R) (testSpin s i j t) (extendSpin X u))=
     if t=s then X u j i k else 0:=by
   by_cases E:t=s <;> simp [testSpin,E,extendSpin,color_test_read]
 simp only [spinPair,map_sum,map_smul,smul_eq_mul,H,mul_ite,mul_zero]
 rw [Finset.sum_comm]
 simp

lemma chargeC_square:chargeC*chargeC=(1:M32):=by
 unfold chargeC
 rw [show (majoranaB*realH)*(majoranaB*realH)=majoranaB*(realH*majoranaB)*realH by simp only [mul_assoc]]
 rw [realH_B,mul_neg,neg_mul,←mul_assoc majoranaB majoranaB realH,majoranaB_square,one_mul]
 unfold realH
 rw [neg_mul_neg,g10_sq]
 norm_num [timeIdx,sig10]

lemma spinCharge_square:spinCharge R*spinCharge R=1:=by
 unfold spinCharge
 rw [←Matrix.map_mul,chargeC_square,Matrix.map_one] <;> simp

lemma charge_lower_same(s t:S16):chargeC (.inr s) (.inr t)=0:=by
 rw [chargeC,majorana_blocks]
 unfold realH timeIdx g10 GA oddA
 simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]

/-- Positive Weyl probes suffice against a negative Weyl residual:
the true charge matrix is invertible, and its same-chirality
lower block is zero. -/
theorem chiral_euler_separation(X:OddSpin N (CoeffOdd R K))
 (negative:∀s:S16,X (.inl s)=0)
 (stationary:∀s:S16,∀i j:Fin N,∀k:K,
    read2 (R:=R) none (some k)
       (spinPair (spinCharge R) (testSpin (.inl s) i j) (extendSpin X))=0):X=0:=by
 funext t i j k
 let v:S32→R:=fun s=>X s i j k
 have E:spinCharge R *ᵥ v=0:=by
  funext s
  rcases s with s|s
  · have H:=stationary s j i k
    rw [read_spin_test] at H
    exact H
  · simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,v,Pi.zero_apply]
    have H:∀t:S16,X (.inl t) i j k=0:=by intro t;rw [negative t];rfl
    simp [H,spinCharge,charge_lower_same]
 have H:=congrArg (fun w:S32→R=>spinCharge R *ᵥ w) E
 rw [Matrix.mulVec_mulVec,spinCharge_square,Matrix.one_mulVec,Matrix.mulVec_zero] at H
 exact congrFun H t

#print axioms read_spin_test
#print axioms chiral_euler_separation
end AdS5CFT4.SUSY.ClassicalSYM
