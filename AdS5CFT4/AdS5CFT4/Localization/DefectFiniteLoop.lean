import AdS5CFT4.Localization.DefectResponse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # True finite-rank SU(N) Wilson polynomial with an actual derivative tower
The source z is λ/(4N); the central U(1) Gaussian factor is subtracted
before differentiating. The finite polynomial is the same measured
Laguerre expression already proved by circleSU_eq, not a replacement
matrix model. This module supports the protected L=1,2 defect data,
for which the indicated single-letter orthogonalization has no extra
multi-trace contaminant on the equator (1802.05201, §3.2). -/
open Real Polynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectFiniteLoop
def P(N:ℕ):ℝ[X]:=∑k∈range N,monomial k ((N.choose (k+1):ℝ)/((N:ℝ)*(k.factorial:ℝ)))
def c(N:ℕ):ℝ:=1/2-1/(2*(N:ℝ))
def D(N:ℕ):ℕ→ℝ[X]
 | 0 =>P N
 | n+1 =>(D N n).derivative+C (c N)*(D N n)
def W(N n:ℕ)(z:ℝ):ℝ:=exp (c N*z)*(D N n).eval z
theorem P_coeff (N k:ℕ):
    (P N).coeff k=(N.choose (k+1):ℝ)/((N:ℝ)*(k.factorial:ℝ)):=by
  by_cases H:k<N
  · simp [P,Finsupp.single_apply,H]
  · simp [P,Finsupp.single_apply,H,Nat.choose_eq_zero_of_lt (by omega : N<k+1)]
theorem P_eval (N:ℕ)(z:ℝ):(P N).eval z=associatedAtNeg N z/(N:ℝ):=by
  unfold P associatedAtNeg
  rw [eval_finsetSum,sum_div];apply sum_congr rfl;intro k _
  rw [eval_monomial];ring
theorem actual {N:ℕ}(H:0< N){z:ℝ}(Z:0≤z):W N 0 z=circleSU N (4*(N:ℝ)*z):=by
  rw [circleSU_eq H _ (by positivity)]
  have NN:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  rw [show 4*(N:ℝ)*z/(4*(N:ℝ))=z by field_simp [NN]]
  unfold W D sourceLoop c
  rw [P_eval,show (1/2-1/(2*(N:ℝ)))*z= -z/(2*N)+z/2 by ring,exp_add];ring
theorem derivative (N n:ℕ)(z:ℝ):HasDerivAt (W N n) (W N (n+1) z) z:=by
  unfold W
  rw [show D N (n+1)=(D N n).derivative+C (c N)*D N n by rfl]
  convert (((hasDerivAt_id z).const_mul (c N)).exp.mul ((D N n).hasDerivAt z)) using 1
  all_goals first | rfl | (funext x;rfl) | (simp only [id_eq,mul_one,eval_add,eval_mul,eval_C];ring)
theorem d₂ (N:ℕ):D N 2=(P N).derivative.derivative+C (2*c N)*(P N).derivative+C ((c N)^2)*P N:=by
  simp only [D,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,map_mul,map_pow,map_ofNat]
  ring
theorem c_form {N:ℕ}(H:0< N):c N=((N:ℝ)-1)/(2*(N:ℝ)):=by
  unfold c;field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne'] <;> ring
theorem choose2 {N:ℕ}(H:1≤ N):2*(N.choose 2:ℝ)=(N:ℝ)*((N:ℝ)-1):=by
  have J:=Nat.choose_succ_right_eq N 1
  have K:=congrArg (fun x:ℕ ↦(x:ℝ)) J
  simp only [Nat.reduceAdd,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub H] at K
  linear_combination K
theorem choose3 {N:ℕ}(H:2≤ N):6*(N.choose 3:ℝ)=(N:ℝ)*((N:ℝ)-1)*((N:ℝ)-2):=by
  have J:=Nat.choose_succ_right_eq N 2
  have K:=congrArg (fun x:ℕ ↦(x:ℝ)) J
  simp only [Nat.reduceAdd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub H] at K
  have C:=choose2 (show 1≤N by omega)
  linear_combination 2*K+((N:ℝ)-2)*C
theorem p0 {N:ℕ}(H:0< N):(P N).eval 0=1:=by
  rw [←coeff_zero_eq_eval_zero,P_coeff];simp [Nat.choose_one_right,show (N:ℝ)≠0 by exact_mod_cast H.ne']
theorem p1 {N:ℕ}(H:0< N):(P N).derivative.eval 0=((N:ℝ)-1)/2:=by
  rw [←coeff_zero_eq_eval_zero,coeff_derivative,P_coeff];norm_num
  have NN:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  field_simp [NN];linear_combination choose2 (show 1≤N by omega)
theorem p2 {N:ℕ}(H:2≤ N):(P N).derivative.derivative.eval 0=((N:ℝ)-1)*((N:ℝ)-2)/6:=by
  rw [←coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative,P_coeff];norm_num
  have NN:(N:ℝ)≠0:=by exact_mod_cast (show 0<N by omega).ne'
  field_simp [NN];linear_combination choose3 H
theorem w0_zero {N:ℕ}(H:0< N):W N 0 0=1:=by simp [W,D,p0 H]
theorem w1_zero {N:ℕ}(H:0< N):W N 1 0=((N:ℝ)^2-1)/(2*(N:ℝ)):=by
  simp only [W,D,eval_add,eval_mul,eval_C,mul_zero,exp_zero,one_mul]
  rw [p0 H,p1 H,c_form H]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne'] <;>ring
theorem w2_zero {N:ℕ}(H:2≤ N):W N 2 0=((N:ℝ)^2-1)*(2*(N:ℝ)^2-3)/(12*(N:ℝ)^2):=by
  unfold W;rw [d₂,mul_zero,exp_zero,one_mul]
  simp only [eval_add,eval_mul,eval_C]
  rw [p0 (show 0<N by omega),p1 (show 0<N by omega),p2 H,c_form (show 0<N by omega)]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast (show 0<N by omega).ne'] <;>ring
theorem W_cont (N n:ℕ):Continuous (W N n):=by unfold W;fun_prop
#print axioms actual
#print axioms derivative
#print axioms w1_zero
#print axioms w2_zero
end AdS5CFT4.Localization.DefectFiniteLoop
