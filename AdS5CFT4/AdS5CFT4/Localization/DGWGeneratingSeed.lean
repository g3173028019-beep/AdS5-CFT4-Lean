import AdS5CFT4.Localization.DGWGeneratingRank
import AdS5CFT4.Localization.DGWRankExamples
/-! Rank-two seed with the chosen normalization of the generating function. See arXiv:2102.09537, arXiv:2210.14038. -/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
open DGWGeneratingTaylor
def Qnew(n:ℕ):ℝ[X]:= C ((n:ℝ)*(n-1:ℝ)/4)*
  (DGWRankPolynomial.numerator n /ₘ (X-C 1))
theorem Qnew_twice(n:ℕ):C (2:ℝ)*Qnew n=DGWRankPolynomial.Q n:=by
  unfold Qnew DGWRankPolynomial.Q
  rw [←mul_assoc,←C_mul]
  congr 1;ring
theorem actual_norm_change(n:ℕ)(t:ℝ):
    2*((Qnew n).eval t/(1+t)^(2*n+1))=DGWRankPolynomial.B n t:=by
  have E:=congrArg (eval t) (Qnew_twice n)
  simp only [eval_mul,eval_C] at E
  unfold DGWRankPolynomial.B
  rw [←E];ring
private def tail(t z:ℝ):ℝ:=W t z*(a t-z*b t)
private theorem gen_shift(t:ℝ):gen t=shifted 2 (tail t):=by
  funext z;unfold gen P shifted tail;ring
private theorem tail_smooth{t:ℝ}(T:0<t)(n:ℕ):ContDiffAt ℝ n (tail t) 0:=by
  apply (smooth_W T n).mul
  fun_prop
theorem first_zero{t:ℝ}(T:0<t):rankCoeff 0 t=0 ∧ rankCoeff 1 t=0:=by
  unfold rankCoeff
  rw [gen_shift,coeff_shift 2 (tail_smooth T 0),coeff_shift 2 (tail_smooth T 1)]
  norm_num
theorem actual_seed{t:ℝ}(T:0<t):
    2*rankCoeff 2 t=DGWRankPolynomial.B 2 t:=by
  unfold rankCoeff
  rw [gen_shift,coeff_shift 2 (tail_smooth T 2)]
  norm_num [coeff,tail,W,A,D,iteratedDeriv_zero]
  have I:0≤t+1:=by linarith
  have E:((t+1)^2)^(-7/2:ℝ)=(t+1)^(-7:ℝ):=by
    rw [←Real.rpow_natCast_mul I 2]
    congr 1;norm_num
  rw [show (-(7/2):ℝ)=(-7/2:ℝ) by ring,E,show (-7:ℝ)= -(7:ℝ) by ring,Real.rpow_neg I,show (7:ℝ)=(7:ℕ) by norm_num,
    Real.rpow_natCast]
  rw [DGWRankExamples.B2]
  unfold a DGWLattice.B₂
  have N:t+1≠0:=by linarith
  have M:1+t≠0:=by linarith
  field_simp [N,M]
  ring
#print axioms actual_norm_change
#print axioms first_zero
#print axioms actual_seed
end AdS5CFT4.Localization.DGWGeneratingAlgebra
