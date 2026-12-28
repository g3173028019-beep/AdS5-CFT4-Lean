import AdS5CFT4.Localization.DGWRankJet
import AdS5CFT4.Localization.DGWLattice
/-! # Independent explicit finite SU(2), SU(3), SU(4) kernels and rank recurrence
These polynomials are obtained by exact evaluation of the original
general Jacobi numerator and monic division, not fitted from the
differential recurrence. The actual rational derivative jets then
verify the first two nontrivial rank transitions of Eq.4.27, prior to
any interchange of hyperbolic derivatives with the full lattice sum.
-/
open Polynomial Finset Finset.Nat Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankExamples
open DGWRankPolynomial DGWRankJet
def q2:ℝ[X]:=C 9*X-C 30*X^2+C 9*X^3
def q3:ℝ[X]:=C 36*X-C 198*X^2+C 252*X^3-C 198*X^4+C 36*X^5
def q4:ℝ[X]:=C 90*X-C 690*X^2+C 1500*X^3-C 2160*X^4+C 1500*X^5-C 690*X^6+C 90*X^7
theorem Q2:Q 2=q2:=by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1:ℝ))
  rw [factor (n:=2) (by decide)]
  unfold numerator first second jacPoly q2
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,Nat.choose]
  simp only [C_ofNat,C_eq_natCast]
  ring
theorem Q3:Q 3=q3:=by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1:ℝ))
  rw [factor (n:=3) (by decide)]
  unfold numerator first second jacPoly q3
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,Nat.choose]
  simp only [C_ofNat,C_eq_natCast]
  ring
theorem Q4:Q 4=q4:=by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1:ℝ))
  rw [factor (n:=4) (by decide)]
  unfold numerator first second jacPoly q4
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,Nat.choose]
  simp only [C_ofNat,C_eq_natCast]
  ring
theorem B2(t:ℝ):B 2 t=DGWLattice.B₂ t:=by unfold B DGWLattice.B₂;rw [Q2];simp [q2] <;>ring
theorem B3(t:ℝ):B 3 t=(36*t-198*t^2+252*t^3-198*t^4+36*t^5)/(1+t)^7:=by unfold B;rw [Q3];simp [q3]
theorem B4(t:ℝ):B 4 t=(90*t-690*t^2+1500*t^3-2160*t^4+1500*t^5-690*t^6+90*t^7)/(1+t)^9:=by
  unfold B;rw [Q4];simp [q4]
def rankJet(p:ℝ[X])(d:ℕ):ℝ[X]:=X*jet (jet (X*p) d) (d+1)
theorem actual_second(p:ℝ[X])(d:ℕ){t:ℝ}(T:0 < t):
    t*deriv (deriv (fun u ↦u*rat p d u)) t=rat (rankJet p d) (d+2) t:=by
  have A:(fun u ↦u*rat p d u)=rat (X*p) d:=by funext u;unfold rat;simp [div_eq_mul_inv];ring
  rw [A]
  have E:deriv (rat (X*p) d)=ᶠ[𝓝 t] rat (jet (X*p) d) (d+1):=by
    filter_upwards [eventually_gt_nhds T] with u U
    exact (rat_D (X*p) d (show 1+u≠0 by positivity)).deriv
  rw [E.deriv_eq,(rat_D (jet (X*p) d) (d+1) (show 1+t≠0 by positivity)).deriv]
  unfold rankJet rat;simp [div_eq_mul_inv];ring
theorem rankJet2:rankJet q2 5=C 2*q3-C 6*(1+X)^2*q2:=by
  unfold rankJet jet q2 q3
  simp [derivative_mul,derivative_add,derivative_sub,derivative_pow]
  simp only [C_ofNat,C_eq_natCast]
  ring
theorem rankJet3:rankJet q3 7=C 6*q4-C 16*(1+X)^2*q3+C 12*(1+X)^4*q2:=by
  unfold rankJet jet q2 q3 q4
  simp [derivative_mul,derivative_add,derivative_sub,derivative_pow]
  simp only [C_ofNat,C_eq_natCast]
  ring
theorem rank23 {t:ℝ}(T:0 < t):
    t*deriv (deriv (fun u ↦u*B 2 u)) t=2*B 3 t-6*B 2 t:=by
  change t*deriv (deriv (fun u ↦u*rat (Q 2) 5 u)) t=_
  rw [Q2,actual_second q2 5 T,rankJet2]
  change _=2*rat (Q 3) 7 t-6*rat (Q 2) 5 t
  rw [Q3,Q2]
  unfold rat
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C,eval_one]
  field_simp [show 1+t≠0 by positivity] <;>ring
theorem rank34 {t:ℝ}(T:0 < t):
    t*deriv (deriv (fun u ↦u*B 3 u)) t=6*B 4 t-16*B 3 t+12*B 2 t:=by
  change t*deriv (deriv (fun u ↦u*rat (Q 3) 7 u)) t=_
  rw [Q3,actual_second q3 7 T,rankJet3]
  change _=6*rat (Q 4) 9 t-16*rat (Q 3) 7 t+12*rat (Q 2) 5 t
  rw [Q4,Q3,Q2]
  unfold rat
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C,eval_one]
  field_simp [show 1+t≠0 by positivity] <;>ring
#print axioms Q2
#print axioms Q4
#print axioms rank23
#print axioms rank34
end AdS5CFT4.Localization.DGWRankExamples
