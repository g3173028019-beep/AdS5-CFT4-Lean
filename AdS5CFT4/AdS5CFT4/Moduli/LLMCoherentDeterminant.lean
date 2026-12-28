import AdS5CFT4.Protected.ExteriorSchur
import AdS5CFT4.Moduli.LLMBargmannSea
/-! The shifted determinant of the full complex gauge matrix is a true
coherent sphere-giant operator, not a fixed Schur diagram. Its polarized
Gaussian overlap equals the off-diagonal LLM Bargmann sea projector;
finite-rank exclusion truncates the exponential. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open AdS5CFT4.Protected
open AdS5CFT4.Protected.Exterior
open Matrix MeasureTheory Finset MvPolynomial
open scoped ComplexConjugate BigOperators
def insertion(N:ℕ)(z:ℂ):Polys N:=(entries N).charpoly.eval (C z)
theorem det_literal(N:ℕ)(z:ℂ):insertion N z=(Matrix.scalar (Fin N) (C z)-entries N).det:=
  Matrix.eval_charpoly _ _

def weight(N j:ℕ)(z:ℂ):ℂ:=(-1)^(N-j)*z^j
theorem slots(N:ℕ)(z:ℂ):
    insertion N z=∑j∈range (N+1),C (weight N j z)*column N (N-j):=by
  rw [insertion,Polynomial.eval_eq_sum_range' (n:=N+1) (by simp [Matrix.charpoly_natDegree_eq_dim])]
  apply sum_congr rfl;intro j hj
  have le:j≤N:=Nat.lt_succ_iff.mp (mem_range.mp hj)
  have v:=charpoly_column N (N-j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self le] at v
  rw [v];simp [weight];ring
theorem pair_sums {N:ℕ} {α β:Type*}(s:Finset α)(t:Finset β)(f:α→Polys N)(g:β→Polys N):
    Gaussian.inner (∑i∈s,f i) (∑j∈t,g j)=∑i∈s,∑j∈t,Gaussian.inner (f i) (g j):=by
  simp_rw [AdS5CFT4.Protected.Gaussian.inner,map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦AdS5CFT4.Protected.Gaussian.integrable_pair (f i) (g j)))]
  simp_rw [integral_finsetSum _ (fun j _↦AdS5CFT4.Protected.Gaussian.integrable_pair _ (g j))]
theorem pair_coeff {N:ℕ}(a b:ℂ)(f g:Polys N):
    Gaussian.inner (C a*f) (C b*g)=(conj a*b)*Gaussian.inner f g:=by
  unfold AdS5CFT4.Protected.Gaussian.inner
  simp_rw [map_mul,eval_C]
  rw [←integral_const_mul];congr 1;funext;ring
theorem different_charge {N j k:ℕ}(h:j≠k):Gaussian.inner (column N j) (column N k)=0:=by
  classical
  rw [column,column,pair_sums]
  apply sum_eq_zero;intro s hs;apply sum_eq_zero;intro t ht
  rw [minor_inner,if_neg];intro eq;subst t
  exact h ((mem_powersetCard.mp hs).2.symm.trans (mem_powersetCard.mp ht).2)

theorem filled_norm {N j:ℕ}(le:j≤N):
    Gaussian.inner (column N (N-j)) (column N (N-j))=(N.factorial:ℂ)/j.factorial:=by
  rw [column_norm,eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero j)]
  have q:=Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N j)
  rw [Nat.sub_sub_self le] at q
  exact_mod_cast q

theorem overlap(N:ℕ)(z w:ℂ):
    Gaussian.inner (insertion N z) (insertion N w)=(N.factorial:ℂ)*projector (range (N+1)) w z:=by
  classical
  rw [slots,slots,pair_sums];simp only [projector,mul_sum]
  apply sum_congr rfl;intro i hi
  have le:i≤N:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Finset.sum_eq_single_of_mem i hi (by
    intro j hj ne
    rw [pair_coeff,different_charge (by have:=mem_range.mp hj;omega),mul_zero])]
  rw [pair_coeff,filled_norm le]
  unfold weight orbital
  simp only [map_mul,map_pow,map_neg,map_one]
  have s:(-1:ℂ)^(N-i)*(-1)^(N-i)=1:=by rw [←mul_pow];simp
  calc _=((-1:ℂ)^(N-i)*(-1)^(N-i))*(w^i*conj z^i)*((N.factorial:ℂ)/i.factorial):=by ring
       _= _:=by rw [s];ring
#print axioms det_literal
#print axioms overlap
end AdS5CFT4.Moduli.LLM.Hole
