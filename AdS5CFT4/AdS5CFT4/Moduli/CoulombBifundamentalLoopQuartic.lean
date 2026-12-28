import AdS5CFT4.Moduli.CoulombBifundamentalLoopColor
import Mathlib.Data.Nat.Choose.Sum
/-! Actual fourth colour trace for a single magnetic-direction
light background in two separated blocks. Binomial expansion is
legitimate only because the true left and right actions commute.
Each term is a trace over the actual rectangular W space. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Matrix Finset
open scoped Matrix Kronecker BigOperators

theorem left_one(N M:ℕ):L M (1:Mat N)=1:=by unfold L;rw [one_kronecker_one]
theorem right_one(N M:ℕ):R N (1:Mat M)=1:=by unfold R;rw [transpose_one,one_kronecker_one]

theorem left_pow {N:ℕ}(M:ℕ)(A:Mat N)(k:ℕ):L M A^k=L M (A^k):=by
  induction k with
  | zero=>simp [left_one]
  | succ k ih=>rw [pow_succ,ih,left_mul,pow_succ]

theorem right_pow {M:ℕ}(N:ℕ)(B:Mat M)(k:ℕ):R N B^k=R N (B^k):=by
  induction k with
  | zero=>simp [right_one]
  | succ k ih=>rw [pow_succ',ih,right_mul,pow_succ]

theorem right_neg {M:ℕ}(N:ℕ)(B:Mat M):R N (-B)= -R N B:=by
  ext i j;simp [R]

theorem adjOp_add {N M:ℕ}(A:Mat N)(B:Mat M):adjOp A B=L M A+R N (-B):=by
  rw [right_neg,adjOp,sub_eq_add_neg]

theorem trace_mul_nat {N M:ℕ}(A:End N M)(k:ℕ):
    (A*(k:End N M)).trace=A.trace*(k:ℂ):=by
  rw [←nsmul_eq_mul']
  change Matrix.traceAddMonoidHom (Pair N M) ℂ (k • A)=_
  rw [map_nsmul,nsmul_eq_mul']
  rfl

theorem binomial_trace {N M:ℕ}(A:Mat N)(B:Mat M):
    ((adjOp A B)^4).trace=∑k∈range 5,(A^k).trace*((-B)^(4-k)).trace*(Nat.choose 4 k:ℂ):=by
  rw [adjOp_add,(left_right_commute A (-B)).add_pow,Matrix.trace_sum]
  apply sum_congr rfl
  intro k hk
  rw [trace_mul_nat,left_pow,right_pow,actual_pair_trace]

theorem actual_fourth_colour_trace {N M:ℕ}(A:Mat N)(B:Mat M):
    ((adjOp A B)^4).trace=(M:ℂ)*(A^4).trace+(N:ℂ)*(B^4).trace
      -4*(A^3).trace*B.trace-4*A.trace*(B^3).trace+6*(A^2).trace*(B^2).trace:=by
  rw [binomial_trace]
  have E2:(-B)^2=B^2:=by noncomm_ring
  have E3:(-B)^3= -(B^3):=by noncomm_ring
  have E4:(-B)^4=B^4:=by noncomm_ring
  norm_num [Finset.sum_range_succ,E2,E3,E4,Matrix.trace_neg,Matrix.trace_one,show Nat.choose 4 2=6 by decide]
  ring

theorem pure_left_trace {N M:ℕ}(A:Mat N):
    ((adjOp A (0:Mat M))^4).trace=(M:ℂ)*(A^4).trace:=by
  rw [actual_fourth_colour_trace]
  norm_num

theorem pure_right_trace {N M:ℕ}(B:Mat M):
    ((adjOp (0:Mat N) B)^4).trace=(N:ℂ)*(B^4).trace:=by
  rw [actual_fourth_colour_trace]
  norm_num

theorem actual_traceless_mixed_quartic {N M:ℕ}(A:Mat N)(B:Mat M)
    (a:A.trace=0)(b:B.trace=0):
    ((adjOp A B)^4).trace-((adjOp A (0:Mat M))^4).trace-
      ((adjOp (0:Mat N) B)^4).trace=6*(A^2).trace*(B^2).trace:=by
  rw [actual_fourth_colour_trace,pure_left_trace,pure_right_trace,a,b]
  ring

#print axioms binomial_trace
#print axioms actual_fourth_colour_trace
#print axioms actual_traceless_mixed_quartic
end AdS5CFT4.Moduli.CoulombBlock.LoopColor
