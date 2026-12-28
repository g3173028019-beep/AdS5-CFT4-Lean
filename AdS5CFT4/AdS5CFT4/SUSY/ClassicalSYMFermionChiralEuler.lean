import AdS5CFT4.SUSY.ClassicalSYMFermionProbe

/-! The actual Dirac residual on positive-complex-Weyl gaugino
fields is negative chirality, and the independent positive Weyl
Grassmann variation coefficients detect all of it. This is a
local algebraic Euler equation; no claim on unitarity/Fierz,
global spacetime integrations or a full nonperturbative theory. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin
variable {R:Type*}[CommRing R][Algebra ℂ R]{K:Type*}{N:ℕ}

def positiveOdd(X:OddSpin N (CoeffOdd R K)):Prop:=∀s:S16,X (.inr s)=0

lemma gamma_upper_zero(i:I10)(s t:S16):g10 i (.inl s) (.inl t)=0:=by
 rcases i with i|i <;>rfl

lemma oddComm_zero(B:EvenColor N R):
 oddComm B (0:OddColor N (CoeffOdd R K))=0:=by
 ext i j
 simp [oddComm,leftOdd,rightOdd]
lemma cov_positive(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N (CoeffOdd R K))
 (d:FermionJet N (CoeffOdd R K))(hp:positiveOdd ψ)(hd:∀i,positiveOdd (d i))(i:I10):
 positiveOdd (covJet B ψ d i):=by
 intro s
 change d i (.inr s)+oddComm (B (labelEquiv i)) (ψ (.inr s))=0
 rw [hp s,hd i s,oddComm_zero,add_zero]
lemma dirac_negative(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N (CoeffOdd R K))
 (d:FermionJet N (CoeffOdd R K))(hp:positiveOdd ψ)(hd:∀i,positiveOdd (d i)):
 ∀s:S16,dirac B ψ d (.inl s)=0:=by
 intro s
 unfold dirac
 rw [Finset.sum_apply]
 apply Finset.sum_eq_zero
 intro i hi
 unfold spinAct
 rw [Fintype.sum_sum_type]
 have H(t:S16):covJet B ψ d i (.inr t)=0:=cov_positive B ψ d hp hd i t
 simp [H,spinGamma,gamma_upper_zero]

theorem positive_Weyl_euler_equiv(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N (CoeffOdd R K))
 (d:FermionJet N (CoeffOdd R K))(hp:positiveOdd ψ)(hd:∀i,positiveOdd (d i)):
 (∀s:S16,∀i j:Fin N,∀k:K,read2 (R:=R) none (some k)
   (spinPair (spinCharge R) (testSpin (.inl s) i j) (extendSpin (dirac B ψ d)))=0)
 ↔ dirac B ψ d=0:=by
 constructor
 · exact chiral_euler_separation (dirac B ψ d) (dirac_negative B ψ d hp hd)
 · intro E s i j k
   rw [read_spin_test,E]
   simp

#print axioms dirac_negative
#print axioms positive_Weyl_euler_equiv
end AdS5CFT4.SUSY.ClassicalSYM
