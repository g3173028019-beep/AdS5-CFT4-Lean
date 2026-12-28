import AdS5CFT4.Localization.JacobiRankCoefficient
import AdS5CFT4.Localization.JacobiRankPolyDeriv
/-! # Independent original Jacobi kernel at the self-reciprocal point
Use the literal finite coefficient representation of the Jacobi polynomial
and its exact coefficientwise calculus. The value t=1 is the derivative
of the actual vanishing numerator, not a guessed analytic continuation. -/
noncomputable section
open Polynomial Finset
namespace AdS5CFT4.Localization.OneBox
open DGWRankPolynomial JacobiRank

theorem jac_d_one(n s:ℕ)(H:s≤n):
    (jacPoly n s).derivative.eval 1=2*(n-s:ℕ)*((2*n-s).choose (n-1):ℝ):=by
  have E:(fun t:ℝ↦(jacPoly n s).eval t)=
    fun t:ℝ↦(((1+X)^(n+1):ℝ[X])*(X+C (t^2))^(n-s)).coeff (n-s+1):=funext fun t↦jac_coefficient n s t H
  have D:HasDerivAt (fun t:ℝ↦t^2) 2 1:=by convert (hasDerivAt_id' (1:ℝ)).pow 2 using 1 <;> norm_num
  have P:=pd_add (pd_const (X:ℝ[X]) 1) (pd_C _ _ _ D)
  generalize h:n-s=m
  cases m with
  | zero=>
      have F:(fun t:ℝ↦(jacPoly n s).eval t)=fun _↦(((1+X)^(n+1):ℝ[X])).coeff 1:=by
        rw [E,h];simp
      rw [←((jacPoly n s).hasDerivAt (1:ℝ)).deriv,F]
      simp [h]
  | succ k=>
      have Q:=pd_mul (pd_const (((1+X)^(n+1):ℝ[X])) 1) (pd_pow P k)
      have J:=Q (k+1+1)
      have F:HasDerivAt (fun t:ℝ↦(jacPoly n s).eval t)
          ((C (2*(k+1:ℝ))*((1+X)^(n+1+k):ℝ[X])).coeff (k+1+1)) 1:=by
        rw [E,h]
        convert J using 1
        simp only [zero_mul,zero_add,one_pow,map_one,add_zero]
        have G:((1+X)^(n+1):ℝ[X])*
            (C (k+1:ℝ)*(X+1)^k*C 2)=C (2*(k+1:ℝ))*((1+X)^(n+1+k):ℝ[X]):=by
          rw [pow_add,map_mul,add_comm X 1]
          ring
        rw [G]
      rw [←((jacPoly n s).hasDerivAt (1:ℝ)).deriv,F.deriv,coeff_C_mul,coeff_one_add_X_pow]
      have I:n+1+k=2*n-s:=by omega
      rw [I]
      have K:(2*n-s)-(k+1+1)=n-1:=by omega
      have N:k+1+1≤2*n-s:=by omega
      rw [←Nat.choose_symm N,K]
      simp [h,Nat.cast_succ]

theorem first_one(n:ℕ):(first n).eval 1=16*(n:ℝ):=by unfold first;simp;ring
theorem second_one(n:ℕ):(second n).eval 1= -8*(n:ℝ):=by unfold second;simp <;>ring
theorem first_d_one(n:ℕ):(first n).derivative.eval 1=24*(n:ℝ):=by
  unfold first
  simp [derivative_mul,derivative_pow]
  ring
theorem second_d_one(n:ℕ):(second n).derivative.eval 1=6-8*(n:ℝ):=by
  unfold second
  simp [derivative_mul,derivative_pow]
  ring

theorem middle_choose{N:ℕ}(H:2≤N):
    ((2*N-1).choose (N-1):ℝ)=((2*N-1).choose N:ℝ):=by
  exact_mod_cast (show (2*N-1).choose (N-1)=(2*N-1).choose N by
    rw [←Nat.choose_symm (n:=2*N-1) (k:=N) (by omega),show 2*N-1-N=N-1 by omega])

theorem lower_choose{N:ℕ}(H:2≤N):
    ((2*N-2).choose (N-1):ℝ)*(2*(N:ℝ)-1)=((2*N-1).choose N:ℝ)*(N:ℝ):=by
  have E:=Nat.choose_mul_succ_eq (2*N-2) (N-1)
  rw [show 2*N-2+1=2*N-1 by omega,show 2*N-1-(N-1)=N by omega] at E
  have J:((2*N-2).choose (N-1):ℝ)*((2*N-1:ℕ):ℝ)=((2*N-1).choose (N-1):ℝ)*(N:ℝ):=by exact_mod_cast E
  rw [Nat.cast_sub (by omega:1≤2*N),Nat.cast_mul,Nat.cast_ofNat,middle_choose H] at J
  exact J

theorem numerator_d_one{N:ℕ}(H:2≤N):
    (numerator N).derivative.eval 1= -12*((2*N-1).choose N:ℝ)/(2*(N:ℝ)-1):=by
  unfold numerator
  rw [derivative_add,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,first_one,second_one,first_d_one,second_d_one,at_one,
    jac_d_one N 2 H,jac_d_one N 1 (by omega)]
  rw [show (N+1)+(N-2)=2*N-1 by omega,show 2*N-2=2*N-2 by rfl]
  have E:(((N+1)+(N-1)).choose N:ℝ)=2*((2*N-1).choose N:ℝ):=by
    simpa only [show N+1+(N-2)=2*N-1 by omega] using central_pair H
  rw [E,middle_choose H]
  push_cast [Nat.cast_sub (by omega:1≤N),Nat.cast_sub H]
  have B:=lower_choose H
  have Z:2*(N:ℝ)-1≠0:=by
    have T:(2:ℝ)≤N:=by exact_mod_cast H
    linarith
  apply (eq_div_iff Z).mpr
  linear_combination (norm:=ring_nf) 32*(N:ℝ)*((N:ℝ)-2)*B

theorem original_B_one{N:ℕ}(H:2≤N):
    DGWRankPolynomial.B N 1=
      -6*(N:ℝ)*(N-1)*((2*N-1).choose N:ℝ)/((2*(N:ℝ)-1)*2^(2*N+1)):=by
  have E:=congrArg (fun p:ℝ[X]↦p.derivative.eval 1) (factor H)
  simp [derivative_mul] at E
  rw [numerator_d_one H] at E
  unfold DGWRankPolynomial.B
  rw [E]
  rw [show (1:ℝ)+1=2 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end AdS5CFT4.Localization.OneBox
