import AdS5CFT4.Protected.GauginoBilinearWick
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Actual selected single adjoint fermionic matrix (fixed Weyl
and R component) in the same measured exterior CAR. No bosonic
commuting trace cyclicity is imposed. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators
abbrev Fock(N:ℕ):=F (N*N)
abbrev Color(N:ℕ):=Fin N×Fin N

def colorMode {N:ℕ}(p:Color N):Mode (N*N):=(finProdFinEquiv p,0,false)
def gen {N:ℕ}(p:Color N):Fock N:= ExteriorAlgebra.ι ℂ (basis (colorMode p))
def mat(N:ℕ):Matrix (Fin N) (Fin N) (Fock N):=fun i j=>gen (i,j)
def traceWord(N k:ℕ):Fock N:=Matrix.trace (mat N^k)

lemma mode_eq {N:ℕ}(p q:Color N):colorMode p=colorMode q↔p=q:=by
 unfold colorMode
 simp

lemma actual_anticommutation {N:ℕ}(p q:Color N):gen p*gen q= -(gen q*gen p):=by
 exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- The actual odd map moving one adjoint generator through k
original matrix entries. The sign uses the literal matrix power. -/
theorem graded_entry {N:ℕ}(p:Color N)(i j:Fin N)(k:ℕ):
 gen p*(mat N^k) i j=((-1:ℂ)^k) • ((mat N^k) i j*gen p):=by
 induction k generalizing i j with
 | zero=>
   simp only [pow_zero,one_smul]
   by_cases h:i=j <;>simp [Matrix.one_apply,h]
 | succ k IH=>
   rw [pow_succ,Matrix.mul_apply,mul_sum,sum_mul,smul_sum]
   apply sum_congr rfl
   intro a _
   calc gen p*((mat N^k) i a*mat N a j)
       = (gen p*(mat N^k) i a)*mat N a j:=by rw [mul_assoc]
     _=((-1:ℂ)^k) • (((mat N^k) i a*gen p)*mat N a j):=by rw [IH,smul_mul_assoc]
     _=((-1:ℂ)^k) • ((mat N^k) i a*(gen p*mat N a j)):=by rw [mul_assoc]
     _=((-1:ℂ)^k) • ((mat N^k) i a*(-(mat N a j*gen p))):=by rw [show gen p*mat N a j= -(mat N a j*gen p) from actual_anticommutation p (a,j)]
     _=((-1:ℂ)^(k+1)) • (((mat N^k) i a*mat N a j)*gen p):=by
       rw [mul_neg,smul_neg,pow_succ,mul_neg,neg_smul,mul_one,mul_assoc]

/-- An exact graded trace identity from the original power: moving
one fermionic entry around the cyclic word contributes (-1)^k. -/
theorem graded_cyclic(N k:ℕ):traceWord N (k+1)=((-1:ℂ)^k) • traceWord N (k+1):=by
 unfold traceWord
 conv_lhs => rw [pow_succ']
 conv_rhs => rw [pow_succ]
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
 simp_rw [smul_sum]
 have E(i j:Fin N):mat N i j*(mat N^k) j i=((-1:ℂ)^k) • ((mat N^k) j i*mat N i j):=graded_entry (i,j) j i k
 simp_rw [E]
 rw [sum_comm]

/-- Every positive even trace vanishes. This is actual Pauli
antisymmetry of the free gauge-invariant word. -/
theorem all_even_traces(N m:ℕ):traceWord N (2*(m+1))=0:=by
 have H:=graded_cyclic N (2*m+1)
 have P:(-1:ℂ)^(2*m+1)= -1:=by rw [pow_succ,pow_mul];norm_num
 rw [P,neg_smul,one_smul] at H
 have E:2*(m+1)=2*m+1+1:=by omega
 rw [E]
 have J:(2:ℂ) • traceWord N (2*m+1+1)=0:=by
   rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul]
   exact add_eq_zero_iff_eq_neg.mpr H
 exact (smul_eq_zero.mp J).resolve_left (by norm_num)

#print axioms actual_anticommutation
#print axioms graded_cyclic
#print axioms all_even_traces
end AdS5CFT4.Protected.FermionTrace
