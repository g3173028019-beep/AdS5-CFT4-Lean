import AdS5CFT4.Gauge.TensorHorizonObstruction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! Actual finite regular Taylor jets at every Matsubara resonance.
The obstruction determinant is exactly the finite linear map of the
original formal differential equation on its first n coefficients.
This does not equate a local horizon degeneracy with a full
boundary Green-function pole or assert convergence of a formal series. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
theorem residual_add (q κ:ℂ) (Y Z:ℂ⟦X⟧):
    residual q κ (Y+Z)=residual q κ Y+residual q κ Z:=by
  unfold residual lowerOp
  simp only [map_add,mul_add];ring
theorem residual_C_mul (q κ c:ℂ) (Y:ℂ⟦X⟧):
    residual q κ (C c*Y)=C c*residual q κ Y:=by
  have D (Z:ℂ⟦X⟧):derivative (C c*Z)=C c*derivative Z:=by
    rw [Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul]
  unfold residual lowerOp
  simp_rw [D]
  ring
def jet (n:ℕ) (a:Fin n→ℂ):ℂ⟦X⟧:=∑j:Fin n,C (a j)*monomial j 1
theorem residual_zero (q κ:ℂ):residual q κ (0:ℂ⟦X⟧)=0:=by unfold residual lowerOp;simp
theorem residual_sum {α:Type*} (q κ:ℂ) (s:Finset α) (f:α→ℂ⟦X⟧):
    residual q κ (∑a∈s,f a)=∑a∈s,residual q κ (f a):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residual_zero]
  | @insert a s hn ih => simp only [Finset.sum_insert hn,residual_add,ih]
theorem jet_actual_matrix (n:ℕ) (κ:ℂ) (a:Fin n→ℂ) (i:Fin n):
    coeff i (residual (horizonQ n) κ (jet n a))=(Matrix.mulVec (hMatrix n κ) a) i:=by
  unfold jet
  rw [residual_sum,map_sum]
  unfold Matrix.mulVec dotProduct hMatrix
  apply Finset.sum_congr rfl
  intro j hj
  rw [residual_C_mul,coeff_C_mul]
  ring
theorem jet_coeff (n:ℕ) (a:Fin n→ℂ) (i:Fin n):
    coeff i (jet n a)=a i:=by
  unfold jet
  rw [map_sum]
  simp_rw [coeff_C_mul,coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj ne
    have E:i.val≠j.val:=fun h=>ne (Fin.ext h.symm)
    simp [E,Ne.symm E]
  · intro i0;exact False.elim (i0 (Finset.mem_univ i))
theorem obstruction_exact_jet (n:ℕ) (κ:ℂ):
    (hMatrix n κ).det=0 ↔ ∃a:Fin n→ℂ,a≠0 ∧ ∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n a))=0:=by
  rw [←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨a,n,E⟩;refine ⟨a,n,fun i=>?_⟩
    rw [jet_actual_matrix,E];rfl
  · rintro ⟨a,n,E⟩;refine ⟨a,n,?_⟩
    funext i;rw [←jet_actual_matrix];exact E i
/-- Coefficients of each lower shifted derivative depend only on
Taylor coefficients at indices at most the row index. -/
theorem shifted_mon_zero {j d m n:ℕ} (hd:d≤j) (hm:m<n) (c:ℂ):
    coeff m (X^j*(derivative^[d]) (monomial n c))=0:=by
  rw [coeff_X_pow_mul']
  by_cases e:j≤m
  · rw [if_pos e,coeff_iterate_derivative,coeff_monomial]
    have ne:m-j+d≠n:=by omega
    rw [if_neg ne,mul_zero]
  · rw [if_neg e]
theorem lower_monomial_zero {m n:ℕ} (hm:m<n) (q κ c:ℂ):
    coeff m (lowerOp q κ (monomial n c))=0:=by
  have A (j:ℕ) (p:2≤j):coeff m (X^j*derivative (derivative (monomial n c)))=0:=shifted_mon_zero p hm c
  have B (j:ℕ) (p:1≤j):coeff m (X^j*derivative (monomial n c))=0:=shifted_mon_zero p hm c
  have B1:coeff m (X*derivative (monomial n c))=0:=by simpa only [pow_one] using B 1 (by norm_num)
  have C:coeff m (X*monomial n c)=0:=by
    simpa only [pow_one,Function.iterate_zero,id_eq] using shifted_mon_zero (d:=0) (j:=1) (by norm_num) hm c
  have M:coeff m (monomial n c)=0:=by rw [coeff_monomial,if_neg hm.ne]
  unfold lowerOp lowP lowQ seriesR
  simp only [add_mul,sub_mul,mul_assoc,map_add,map_sub,coeff_C_mul]
  rw [A 2 (by norm_num),A 3 (by norm_num),A 4 (by norm_num),A 5 (by norm_num),
    B1,B 2 (by norm_num),B 3 (by norm_num),B 4 (by norm_num),M,C]
  ring
/-- First n equations are unaffected by adding an arbitrary nth
Taylor coefficient at exactly q=−2n. We use the true sparse
differential operator, not a formal label for the horizon mode. -/
theorem nth_coefficient_free {n:ℕ} (p:0<n) (κ c:ℂ) (i:Fin n):
    coeff i (residual (horizonQ n) κ (monomial n c))=0:=by
  have hi:i.val<n:=i.isLt
  -- The actual first n−1 rows have no coefficient of the nth power;
  -- at the final row the indicial coefficient vanishes.
  rw [residual_coeff]
  have L:=lower_monomial_zero (m:=i.val) hi (horizonQ n) κ c
  rw [L,add_zero,coeff_monomial]
  by_cases E:i.val+1=n
  · have J:indicial (horizonQ n) i=0:=(indicial_matsubara n i).2 E
    rw [J,zero_mul]
  · simp [E,Ne.symm E]
#print axioms obstruction_exact_jet
#print axioms nth_coefficient_free
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

