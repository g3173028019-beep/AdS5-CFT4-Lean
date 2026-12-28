import AdS5CFT4.SUSY.CompactMixedScalarCharacteristic
import AdS5CFT4.SUSY.CompactMixedRelationWordNormal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! The actual centered scalar matrix obeys a monic finite-rank
recursion in its genuine commuting creation subalgebra. Multiplying
by an arbitrary ending word gives a trace recursion in the original
operator ring, hence also in the physical one-loop relation quotient. -/
noncomputable section
open BigOperators Matrix Polynomial
open scoped IsMulCommutative
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma charpoly_power_sum {R:Type*}[CommRing R]{n:Type*}[Fintype n][DecidableEq n]
    (A:Matrix n n R):
    A^(Fintype.card n)=-(∑k∈Finset.range (Fintype.card n),Matrix.diagonal (fun _=>A.charpoly.coeff k)*A^k):=by
  nontriviality R
  have D:=Matrix.charpoly_natDegree_eq_dim A
  have C:A.charpoly.coeff (Fintype.card n)=1:=by
    rw [←D];exact A.charpoly_monic.coeff_natDegree
  have E:=A.charpoly.as_sum_range
  rw [D,Finset.sum_range_succ,C,monomial_one_right_eq_X_pow] at E
  have H:=Matrix.aeval_self_charpoly A
  rw [E,map_add,map_sum, map_pow,aeval_X] at H
  simp only [aeval_monomial,Matrix.algebraMap_eq_diagonal] at H
  exact eq_neg_of_add_eq_zero_left H

def scalarCoeff(N k:ℕ):Op N:=(scalarCreatorMat N).charpoly.coeff k

theorem actual_scalar_power_recursion(N:ℕ):
    relZ N^N=-(∑k∈Finset.range N,Matrix.diagonal (fun _=>scalarCoeff N k)*relZ N^k):=by
  have E:=charpoly_power_sum (scalarCreatorMat N)
  rw [Fintype.card_fin] at E
  let f:Matrix (Fin N) (Fin N) (scalarCreatorAlg N)→+*OpMat N:=
    (scalarCreatorAlg N).val.toRingHom.mapMatrix
  have H:=congrArg f E
  simp only [map_pow,map_neg,map_sum,map_mul] at H
  have A:f (scalarCreatorMat N)=relZ N:=scalarCreatorMat_read N
  have B:∀k,f (Matrix.diagonal (fun _=>(scalarCreatorMat N).charpoly.coeff k))=
      Matrix.diagonal (fun _=>scalarCoeff N k):=by
    intro k
    ext i j
    by_cases J:i=j <;>simp [f,scalarCoeff,Matrix.diagonal_apply,J]
  simpa only [A,B] using H

lemma diagonal_trace_mul{N:ℕ}(c:Op N)(A:OpMat N):
    Matrix.trace (Matrix.diagonal (fun _=>c)*A)=c*Matrix.trace A:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Finset.mul_sum]

theorem actual_trace_power_recursion(N b:ℕ)(W:OpMat N):
    Matrix.trace (relZ N^(N+b)*W)=
      -(∑k∈Finset.range N,scalarCoeff N k*Matrix.trace (relZ N^(k+b)*W)):=by
  have E:=actual_scalar_power_recursion N
  rw [pow_add,E]
  simp only [neg_mul,Finset.sum_mul,Matrix.trace_neg,Matrix.trace_sum, mul_assoc,diagonal_trace_mul,←pow_add]

theorem actual_scalar_coefficient_stable(N k:ℕ):relStable (scalarCoeff N k):=
  scalarCreatorAlg_stable N ((scalarCreatorMat N).charpoly.coeff k)

#print axioms actual_scalar_power_recursion
#print axioms actual_trace_power_recursion
#print axioms actual_scalar_coefficient_stable
end AdS5CFT4.SUSY.CompactMixed
