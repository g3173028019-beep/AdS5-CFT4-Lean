import AdS5CFT4.Localization.DGWBorelPole
/-! Exact convergent Taylor coefficients of the original Borel kernel.
Translate its actual polynomial numerator to the singular-point coordinate
x=1+t. Every finite coefficient then multiplies a genuine inverse integer
power; the geometric-binomial series is a theorem, not a formal fit. -/
noncomputable section
open Real Polynomial Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

def shiftedQ(n:ℕ):ℝ[X]:=(Q n).comp (X-C 1)
theorem shifted_at_zero(n:ℕ):(shiftedQ n).coeff 0=(Q n).eval (-1):=by
  rw [Polynomial.coeff_zero_eq_eval_zero,shiftedQ,eval_comp];simp

theorem shifted_degree {n:ℕ}(N:2≤n):(shiftedQ n).natDegree<2*n:=by
  have H:=natDegree_comp_le (p:=Q n) (q:=X-C (1:ℝ))
  rw [natDegree_X_sub_C,mul_one] at H
  have D:=Q_degree N
  unfold shiftedQ
  omega

def qshift(n i:ℕ):ℝ:=(shiftedQ n).coeff i
def TaylorCoeff(n k:ℕ):ℝ:=(-1:ℝ)^k*∑i∈range (2*n),qshift n i*((k+(2*n-i)).choose (2*n-i):ℝ)

theorem actual_partial_fraction {n:ℕ}(N:2≤n){t:ℝ}(T:t≠ -1):
    B n t=∑i∈range (2*n),qshift n i/(1+t)^(2*n-i+1):=by
  have E:(shiftedQ n).eval (1+t)=(Q n).eval t:=by
    rw [shiftedQ,eval_comp];simp only [eval_sub,eval_X,eval_C];ring_nf
  unfold B
  rw [←E,Polynomial.eval_eq_sum_range' (shifted_degree N),Finset.sum_div]
  apply sum_congr rfl;intro i I
  have L:=Finset.mem_range.mp I
  have D:1+t≠0:=fun A↦T (by linarith)
  rw [show 2*n+1=i+(2*n-i+1) by omega,pow_add]
  unfold qshift
  field_simp [D]

theorem actual_B_series {n:ℕ}(N:2≤n){t:ℝ}(T:|t|<1):
    HasSum (fun k↦TaylorCoeff n k*t^k) (B n t):=by
  have H(i:ℕ):HasSum (fun k↦qshift n i*((k+(2*n-i)).choose (2*n-i):ℝ)*(-t)^k)
      (qshift n i/(1+t)^(2*n-i+1)):=by
    have A:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (2*n-i) (r:= -t)
      (by simpa [Real.norm_eq_abs] using T)
    simpa [mul_assoc,sub_neg_eq_add,div_eq_mul_inv,add_comm] using A.mul_left (qshift n i)
  have S:=hasSum_sum (s:=range (2*n)) (fun i _↦H i)
  rw [←actual_partial_fraction N (show t≠ -1 by intro E;subst t;norm_num at T)] at S
  convert S using 1
  funext k
  unfold TaylorCoeff
  rw [show -t=(-1:ℝ)*t by ring,mul_pow,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _;ring

#print axioms actual_partial_fraction
#print axioms actual_B_series
end AdS5CFT4.Localization.DGWRankPolynomial
