import AdS5CFT4.Localization.JacobiRankCertificate
import AdS5CFT4.Localization.DGWRankPolynomial
/-! # Exact literal Jacobi coefficient as a single ordinary polynomial coefficient
Apply the actual binomial theorem and finite convolution. The coefficient
of a product of two ordinary powers replaces the original two-variable
finite Jacobi sum without any generating-function assumption.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.JacobiRank
open DGWRankPolynomial

theorem jac_reindexed(n s:ℕ)(t:ℝ)(H:s≤n):
    (jacPoly n s).eval t=∑j∈range (n-s+1),((n+1).choose (j+1):ℝ)*((n-s).choose j:ℝ)*t^(2*j):=by
  unfold jacPoly
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_mul]
  have E:(∑ij∈antidiagonal n,((n+1).choose ij.1:ℝ)*((n-s).choose ij.2:ℝ)*t^(2*ij.2))=
      ∑ij∈antidiagonal n,((n+1).choose ij.2:ℝ)*((n-s).choose ij.1:ℝ)*t^(2*ij.1):=by
    exact (Nat.sum_antidiagonal_swap (n:=n) (f:=fun ij:ℕ×ℕ↦
      ((n+1).choose ij.1:ℝ)*((n-s).choose ij.2:ℝ)*t^(2*ij.2))).symm
  rw [E,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j↦((n+1).choose j:ℝ)*((n-s).choose i:ℝ)*t^(2*i)) n]
  rw [←sum_subset (s₁:=range (n-s+1)) (s₂:=range (n+1)) (range_mono (by omega)) (by
    intro j hj h
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range,not_lt] at h;omega:n-s<j),Nat.cast_zero,mul_zero,zero_mul])]
  apply sum_congr rfl
  intro j hj
  rw [←Nat.choose_symm (n:=n+1) (k:=j+1) (by have J:=mem_range.mp hj;omega),show n+1-(j+1)=n-j by omega]

theorem jac_coefficient(n s:ℕ)(t:ℝ)(H:s≤n):
    (jacPoly n s).eval t=(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-s)).coeff (n-s+1):=by
  rw [jac_reindexed n s t H,coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_one_add_X_pow,coeff_X_add_C_pow]
  conv_rhs => rw [sum_range_succ']
  have Z:(n-s).choose (n-s+1-0)=0:=Nat.choose_eq_zero_of_lt (by omega)
  rw [Z,Nat.cast_zero,mul_zero,mul_zero,add_zero]
  apply sum_congr rfl
  intro j J
  have K:=mem_range.mp J
  rw [show n-s+1-(j+1)=n-s-j by omega,show n-s-(n-s-j)=j by omega,
    ←Nat.choose_symm (n:=n-s) (k:=j) (by omega),pow_mul]
  ring

theorem V_coeff(n:ℕ)(t:ℝ)(H:2≤n):
    ((P t)^(n-2)*V (n:ℝ) t).coeff n=
    ((n:ℝ)*(n-1:ℝ)/2)*((first n).eval t*(jacPoly n 2).eval t+
      (second n).eval t*(jacPoly n 1).eval t):=by
  rw [jac_coefficient n 2 t H,jac_coefficient n 1 t (by omega)]
  let f:ℝ:=(first n).eval t
  let g:ℝ:=(second n).eval t
  have E:A (n:ℝ) t=f+g:=by unfold A f g first second;simp;ring
  have J:B (n:ℝ) t=g*t^2:=by unfold B g second;simp;ring
  rw [V,E,J,P,mul_pow]
  have W:((1+X)^(n-2)*(X+C (t^2))^(n-2)*
      (C ((n:ℝ)*(n-1)/2)*(1+X)^3*(C (f+g)*X+C (g*t^2))))=
      C ((n:ℝ)*(n-1)/2)*
      (C f*X*(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-2))+
       C g*(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-1))):=by
    rw [show n+1=(n-2)+3 by omega,pow_add,show n-1=n-2+1 by omega,pow_succ]
    apply Polynomial.funext
    intro x
    simp only [eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_one]
    ring
  rw [W]
  have S:(X*(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-2))).coeff n=
      (((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-2)).coeff (n-2+1):=by
    rw [←pow_one (X:ℝ[X]),coeff_X_pow_mul',if_pos (by omega:1≤n),show n-1=n-2+1 by omega]
  rw [show C f*X*(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-2))=
    C f*(X*(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-2))) by ring]
  simp only [coeff_C_mul,coeff_add,S]
  rw [show n-1+1=n by omega]

#print axioms jac_coefficient
#print axioms V_coeff
end AdS5CFT4.Localization.JacobiRank
