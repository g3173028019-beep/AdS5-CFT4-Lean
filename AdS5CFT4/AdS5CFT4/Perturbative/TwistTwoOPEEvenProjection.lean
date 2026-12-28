import AdS5CFT4.Perturbative.TwistTwoOPELegendreExpand
/-! The even-spin projection of the true Legendre expansion is
the symmetrized monomial exactly, including its whole polynomial,
not merely a finite set of benchmark spins. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Polynomial Finset AdS5CFT4.SUSY.RChannel

theorem actual_parity(j:ℕ)(x:ℝ):
    (realLeg j).eval (1-x)=(-1:ℝ)^j*(realLeg j).eval x:=by
  have H:=shiftedLegendre_eval_symm j (1-x:ℝ)
  simp only [sub_sub_cancel] at H
  simpa [realLeg,eval_map,aeval_def] using H

def unsignedExpansion(m:ℕ):ℝ[X]:=
  ∑ j∈range (m+1),C (legWeight m j)*realLeg j

theorem unsigned_expansion(m:ℕ):(1-X:ℝ[X])^m=unsignedExpansion m:=by
  apply Polynomial.funext
  intro x
  have E:=congrArg (fun p:ℝ[X]=>p.eval (1-x)) (actual_monomial_expansion m)
  simp only [signedExpansion,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C] at E
  simp_rw [actual_parity] at E
  simp only [eval_pow,eval_sub,eval_one,eval_X,unsignedExpansion,eval_finsetSum,eval_mul,eval_C]
  rw [E]
  apply sum_congr rfl
  intro j _
  calc
    _=((-1:ℝ)^j*(-1)^j)*legWeight m j*(realLeg j).eval x:=by ring
    _=_:=by rw [sign_square,one_mul]

def evenExpansion(m:ℕ):ℝ[X]:=
  ∑ j∈range (m+1),if Even j then C (legWeight m j)*realLeg j else 0

theorem actual_even_expansion(m:ℕ):
    evenExpansion m=C (1/2:ℝ)*((X:ℝ[X])^m+(1-X)^m):=by
  rw [actual_monomial_expansion m,unsigned_expansion m]
  unfold signedExpansion unsignedExpansion evenExpansion
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h:Even j
  · rw [if_pos h,h.neg_one_pow,one_mul,←add_mul,←map_add,←mul_assoc,←map_mul]
    congr 2
    ring
  · have O:Odd j:=Nat.not_even_iff_odd.mp h
    rw [if_neg h,O.neg_one_pow,neg_one_mul,map_neg,neg_mul,neg_add_cancel,mul_zero]

theorem eval_leg_zero(j:ℕ):(realLeg j).eval 0=1:=by
  rw [←coeff_zero_eq_eval_zero,realLeg,coeff_map,coeff_shiftedLegendre]
  simp

theorem actual_even_weights(m:ℕ)(h:0<m):
    (∑ j∈range (m+1),if Even j then legWeight m j else 0)=1/2:=by
  have E:=congrArg (fun p:ℝ[X]=>p.eval 0) (actual_even_expansion m)
  simp only [evenExpansion,eval_finsetSum,eval_mul,eval_C,eval_add,
    eval_pow,eval_X,eval_sub,eval_one,mul_one,zero_pow h.ne',
    sub_zero,one_pow,zero_add] at E
  have A(j:ℕ): (if Even j then C (legWeight m j)*realLeg j else 0).eval 0=
      if Even j then legWeight m j else 0:=by
    split_ifs <;>simp [eval_leg_zero]
  simpa only [A] using E

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_even_expansion
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_even_weights
