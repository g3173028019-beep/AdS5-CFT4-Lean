import AdS5CFT4.Perturbative.TraceWord
import AdS5CFT4.Perturbative.BargmannTransport

/-! # The actual Gaussian adjoint of a quadratic trace splits any single trace
All positions of the differentiated cyclic word are counted, including the two
empty-strand splittings which equal the color rank times a surviving trace.
This is an all-rank identity, not genus counting or a planar replacement. -/
noncomputable section
namespace AdS5CFT4.Protected.TraceSplit
open Finset MvPolynomial Perturbative.BargmannTransport
open scoped Classical
variable {N : ℕ}
abbrev P (N : ℕ) := MvPolynomial (Fin N × Fin N) ℂ
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) (P N)
def mat (N : ℕ) : M N := fun i j => X (i,j)
def tr (N k : ℕ) : P N := ((mat N)^k).trace
def dx (i j : Fin N) (A : M N) : M N := fun a b => pderiv (i,j) (A a b)

theorem dx_mul (i j : Fin N) (A B : M N) :
    dx i j (A*B) = dx i j A * B + A * dx i j B := by
  apply Matrix.ext; intro a b
  simp only [dx,Matrix.mul_apply,map_sum,pderiv_mul,Finset.sum_add_distrib,Matrix.add_apply]

theorem dx_gen (i j : Fin N) : dx i j (mat N) = Matrix.single i j 1 := by
  ext a b : 2
  simp [dx,mat,Matrix.single_apply,Pi.single_apply,Prod.ext_iff,eq_comm]

theorem dx_pow (i j : Fin N) (k : ℕ) :
    dx i j ((mat N)^k) = ∑ a ∈ range k,
      (mat N)^a * Matrix.single i j 1 * (mat N)^(k-1-a) := by
  induction k with
  | zero =>
    ext a b : 2
    by_cases h : a=b <;> simp [dx,Matrix.one_apply,h,pderiv_one]
  | succ k ih =>
    rw [pow_succ,dx_mul,dx_gen,ih,Finset.sum_mul, sum_range_succ]
    simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, mul_one]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro a ha
    rw [show k-a=k-1-a+1 by have a' := mem_range.mp ha; omega,pow_succ,Matrix.mul_assoc]

theorem derivative_trace (i j : Fin N) (k : ℕ) :
    pderiv (i,j) (tr N (k+1)) = (k+1) • ((mat N)^k) j i := by
  have h : pderiv (i,j) (tr N (k+1)) = (dx i j (mat N^(k+1))).trace := by
    simp [tr,dx,Matrix.trace,Matrix.diag]
  rw [h,dx_pow,Matrix.trace_sum]
  simp only [Nat.add_one_sub_one, Perturbative.trace_sandwich,← pow_add]
  rw [Finset.sum_congr rfl (g:=fun (_:ℕ) => (mat N^k) j i) (by
    intro a ha
    rw [Nat.sub_add_cancel (by have h' := mem_range.mp ha; omega)])]
  simp

def lap (G : P N) : P N := ∑ i : Fin N, ∑ j : Fin N, pderiv (j,i) (pderiv (i,j) G)
def centerDeriv (G : P N) : P N := ∑ i : Fin N, pderiv (i,i) G

private theorem d_entry (i j a b : Fin N) (k : ℕ) :
    pderiv (i,j) ((mat N^(k+1)) a b) =
    ∑ r ∈ range (k+1), (mat N^r) a i * (mat N^(k-r)) j b := by
  change dx i j (mat N^(k+1)) a b = _
  rw [dx_pow,Matrix.sum_apply]
  simp only [Nat.add_one_sub_one,Perturbative.sandwich_entry]

/-- The double-line cut associated to a Tr(Z²) insertion, with the complete
multiplicity k+2 and all channel sizes r=0,...,k. -/
theorem cut (k : ℕ) :
    lap (tr N (k+2)) = (k+2) • ∑ r ∈ range (k+1), tr N r * tr N (k-r) := by
  simp only [lap,derivative_trace, map_nsmul, d_entry]
  simp only [←Finset.smul_sum]
  apply congrArg ((k+2) • ·)
  simp_rw [Finset.sum_comm (s:=univ) (t:=range (k+1))]
  apply sum_congr rfl
  intro r _
  simp only [tr,Matrix.trace,Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]

theorem center_first (k : ℕ) : centerDeriv (tr N (k+1))=(k+1) • tr N k := by
  simp only [centerDeriv,derivative_trace, ←Finset.smul_sum]
  rfl

theorem center_second (k : ℕ) :
    centerDeriv (centerDeriv (tr N (k+2))) = ((k+2)*(k+1)) • tr N k := by
  have h (m : ℕ) (G : P N) : centerDeriv (m • G)=m • centerDeriv G := by
    simp only [centerDeriv,map_nsmul,Finset.smul_sum]
  rw [center_first,h,center_first,mul_smul]

/-- Color-projector subtraction on arbitrary matrices. No interacting Ward identity
is involved; this is the classical differential operator for the traceless covariance. -/
theorem traceless_cut (k : ℕ) :
    lap (tr N (k+2)) - ((N:ℂ)⁻¹) • centerDeriv (centerDeriv (tr N (k+2))) =
      (k+2) • ∑ r ∈ range (k+1), tr N r * tr N (k-r) -
      ((N:ℂ)⁻¹) • (((k+2)*(k+1)) • tr N k) := by rw [cut,center_second]

theorem tr_two (N : ℕ) : tr N 2 = ∑ i : Fin N, ∑ j : Fin N, X (i,j) * X (j,i) := by
  simp [tr,pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,mat]

theorem adjoint (F G : P N) :
    Gaussian.inner (tr N 2 * F) G = Gaussian.inner F (lap G) := by
  rw [tr_two,Finset.sum_mul,inner_sum_left]
  simp_rw [Finset.sum_mul,inner_sum_left, mul_assoc,actual_adjoint]
  simp [lap,inner_sum_right]

/-- A measured extremal three-point family. F can be a linear combination of
any trace partitions (or any other holomorphic polynomial), at finite N. -/
theorem measured_extremal (F : P N) (k : ℕ) :
    Gaussian.inner (tr N 2 * F) (tr N (k+2)) =
      Gaussian.inner F ((k+2) • ∑ r ∈ range (k+1), tr N r*tr N (k-r)) := by
  rw [adjoint,cut]

end AdS5CFT4.Protected.TraceSplit
#print axioms AdS5CFT4.Protected.TraceSplit.measured_extremal
#print axioms AdS5CFT4.Protected.TraceSplit.traceless_cut
