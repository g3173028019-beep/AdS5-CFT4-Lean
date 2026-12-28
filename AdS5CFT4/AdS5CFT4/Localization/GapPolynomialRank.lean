import AdS5CFT4.Localization.GapLaplaceSecond
import AdS5CFT4.Localization.GapGaussianLaplace
/-! # The exact Hermite gap rank relation, from independently measured Laplace channels
Injectivity of the genuine transform removes the source altogether.
No fitted rank values, formal Gaussian manipulation, or assumed
all-rank Jacobi rational kernel identity is used.
-/
noncomputable section
open Real Polynomial MeasureTheory ProbabilityTheory
namespace AdS5CFT4.Localization.GapRank
open JointHermite

theorem G2_gap(n:ℕ)(t:ℝ):G2 (gapPolynomial (n+2)) t=laplace n t:=by
  unfold G2 laplace
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z↦mul_comm _ _)

def gap1(n:ℕ)(t:ℝ):ℝ:=direct1 (n+2) t-exchange1 (n+2) t
def gap2(n:ℕ)(t:ℝ):ℝ:=direct2 (n+2) t-exchange2 (n+2) t

theorem gap1_measured(n:ℕ)(t:ℝ):G2 (X*gapPolynomial (n+2)) t=gap1 n t:=by
  have H:=G2_deriv (gapPolynomial (n+2)) t
  have E:G2 (gapPolynomial (n+2))=(fun t↦dTrace (n+2) t-exchange (n+2) t):=by
    funext x
    rw [G2_gap,laplace_diagrams,direct_shape,dTrace]
  rw [E] at H
  exact H.unique ((dTrace_source (n+2) t).sub (exchange_source (n+1) t))

theorem gap2_measured(n:ℕ)(t:ℝ):G2 (X^2*gapPolynomial (n+2)) t=gap2 n t:=by
  have H:=G2_deriv (X*gapPolynomial (n+2)) t
  rw [show G2 (X*gapPolynomial (n+2))=gap1 n from funext (gap1_measured n),
    show X*(X*gapPolynomial (n+2))=X^2*gapPolynomial (n+2) by ring] at H
  exact H.unique ((direct1_hasDeriv (n+2) t).sub (exchange1_hasDeriv (n+2) t))

def op(p:ℝ[X]):ℝ[X]:=C (1/4:ℝ)*(shift (shift (X^2*p))+C 3*shift (X*p))

theorem op_transform(p:ℝ[X])(t:ℝ):G2 (op p) t=
    t^2/4*G2 (X^2*p) t+3*t/4*G2 (X*p) t:=by
  rw [op,G2_C_mul,G2_add,G2_C_mul,shift_transform,shift_transform,shift_transform]
  ring

theorem op_gap(n:ℕ)(t:ℝ):G2 (op (gapPolynomial (n+2))) t=directL (n+2) t-exchangeL (n+2) t:=by
  rw [op_transform,gap1_measured,gap2_measured,gap1,gap2,←directL_calc,←exchangeL_calc]
  ring

def rankPoly(n:ℕ):ℝ[X]:=
    C ((n+3:ℝ)*(n+2))*gapPolynomial (n+4)-
      C (2*((n+3:ℝ)^2-1))*gapPolynomial (n+3)+C ((n+3:ℝ)*(n+4))*gapPolynomial (n+2)

theorem rank_measured(n:ℕ):rankPoly n=op (gapPolynomial (n+3)):=by
  apply sub_eq_zero.mp
  apply G2_injective
  intro t
  rw [G2_sub,op_gap (n+1),rankPoly,G2_add,G2_sub,G2_C_mul,G2_C_mul,G2_C_mul]
  rw [show n+4=(n+2)+2 by omega,show n+3=(n+1)+2 by omega]
  simp_rw [G2_gap,laplace_diagrams,direct_shape]
  have D:=direct_rank (n+1) t
  have Q:=exchange_rank (n+1) t
  unfold R at D Q
  unfold dTrace at D
  push_cast at D Q
  linear_combination (norm:=ring_nf) D-Q

#print axioms gap1_measured
#print axioms gap2_measured
#print axioms rank_measured
end AdS5CFT4.Localization.GapRank
