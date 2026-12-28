import AdS5CFT4.SUSY.ClassicalWeylPhysicalSpin
import AdS5CFT4.SUSY.ClassicalWeylBosonicAction
import AdS5CFT4.SUSY.ClassicalSYMFermionJet
/-! Actual smooth coefficients of Grassmann-odd gaugino fields,
with the original finite-colour Yukawa term and the measured
MW spin matrices. The local product derivative acts on each
coefficient and not on the independent odd generators. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Gauge AdS5CFT4.Moduli.LandauW
variable {N:ℕ}{K:Type*}
abbrev Odd(N:ℕ)(K:Type*):=OddSpin N (CoeffOdd Smooth K)
lemma jet_product(f:Smooth)(μ:Space)(ψ:Odd N K):
 jetSpin continuum μ (f • ψ)=continuum.partialD μ f • ψ+f • jetSpin continuum μ ψ:=by
 funext s i j k
 exact continuum.leibniz μ f (ψ s i j k)
def oddCov(B:Connection N Smooth)(μ:Space)(ψ:Odd N K):Odd N K:=
 jetSpin continuum μ ψ+adjointOdd (B μ) ψ
theorem actual_oddCov_product(B:Connection N Smooth)(μ:Space)(f:Smooth)(ψ:Odd N K):
 oddCov B μ (f • ψ)=continuum.partialD μ f • ψ+f • oddCov B μ ψ:=by
 rw [oddCov,jet_product,adjoint_smul]
 simp [oddCov,smul_add]
 abel
lemma spin_addR(A:SpinMat Smooth)(ψ χ:Odd N K):
 spinAct A (ψ+χ)=spinAct A ψ+spinAct A χ:=by
 funext s
 simp [spinAct,Pi.add_apply,smul_add,Finset.sum_add_distrib]
lemma spin_scaleR(A:SpinMat Smooth)(f:Smooth)(ψ:Odd N K):
 spinAct A (f • ψ)=f • spinAct A ψ:=by
 funext s
 simp only [spinAct,Pi.smul_apply,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl
 intro t _
 rw [mul_comm]
lemma spin_scaleL(A:SpinMat Smooth)(f:Smooth)(ψ:Odd N K):
 spinAct (f • A) ψ=f • spinAct A ψ:=by
 funext s
 simp [spinAct,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
lemma spin_sumL{I:Type*}[Fintype I](A:I→SpinMat Smooth)(ψ:Odd N K):
 spinAct (∑i:I,A i) ψ=∑i:I,spinAct (A i) ψ:=by
 funext s
 simp only [spinAct,Finset.sum_apply,Matrix.sum_apply,Finset.sum_smul]
 exact Finset.sum_comm
lemma spin_mul(A B:SpinMat Smooth)(ψ:Odd N K):
 spinAct A (spinAct B ψ)=spinAct (A*B) ψ:=by
 funext s
 simp only [spinAct,Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,smul_smul]
 exact Finset.sum_comm
lemma adjoint_even_scale(B:C N)(f:Smooth)(ψ:Odd N K):
 adjointOdd (f • B) ψ=f • adjointOdd B ψ:=by
 funext s i j
 simp [adjointOdd,oddComm,leftOdd,rightOdd,smul_sub,Finset.smul_sum,smul_smul,mul_comm]
def spinScale(u:Smooth):Smooth:=expS (lconst (-(3/2:ℂ))*u)
theorem actual_spinScale_deriv(u:Smooth)(μ:Space):
 continuum.partialD μ (spinScale u)=
 -(spinScale u*lconst (3/2:ℂ)*v u μ):=by
 unfold spinScale v lconst
 rw [actual_exp_deriv,continuum.leibniz,d_constant,zero_mul,zero_add,map_neg]
 ring
theorem spinScale_square(u:Smooth):(spinScale u)^2=(b u)^3:=by
 ext x
 change (Complex.exp (-(3/2:ℂ)*u.val x))^2=(Complex.exp (-u.val x))^3
 rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
def internalGamma(i:ScalarLabel):SpinMat Smooth:=spinGamma Smooth (labelEquiv.symm (.inr i))
def flatOddSpace(B:Connection N Smooth)(ψ:Odd N K):Odd N K:=
 ∑μ:Space,spinAct (smoothGamma μ) (oddCov B μ ψ)
def flatOddYukawa(Y:Scalars N)(ψ:Odd N K):Odd N K:=
 ∑i:ScalarLabel,spinAct (internalGamma i) (adjointOdd (Y i) ψ)
def flatOddDirac(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):Odd N K:=
 flatOddSpace B ψ+flatOddYukawa Y ψ
theorem actual_original_Dirac(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 ClassicalSYM.dirac (pack B Y) ψ (reducedJet continuum ψ)=flatOddDirac B Y ψ:=by
 unfold ClassicalSYM.dirac covJet reducedJet flatOddDirac flatOddSpace flatOddYukawa oddCov
 have E:=Equiv.sum_comp labelEquiv (fun l:Label=>spinAct (spinGamma Smooth (labelEquiv.symm l))
  (Sum.elim (fun μ=>jetSpin continuum μ ψ) (fun _=>0) l+adjointOdd (pack B Y l) ψ))
 rw [Fintype.sum_sum_type] at E
 simpa [pack,smoothGamma,physIdx,internalGamma] using E
#print axioms actual_oddCov_product
#print axioms actual_spinScale_deriv
#print axioms spinScale_square
#print axioms actual_original_Dirac
end AdS5CFT4.SUSY.ClassicalWeyl
