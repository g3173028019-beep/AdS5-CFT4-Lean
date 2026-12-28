import AdS5CFT4.Localization.SchurGrandExtract
/-! At fixed physical Schur fugacity q=u^4∈(0,1), independent
uniform control of all rank-dependent correction terms.
The first finite-color correction has exponential q^(N+1)
with coefficient −(N+2), without exchanging a formal genus
series or assigning the term to a classical brane. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGrand

theorem binom_nonneg(N n:ℕ):0≤binomWeight N n:=by unfold binomWeight;split <;>positivity
theorem binom_bound(N n:ℕ):binomWeight N n≤2*(N+1:ℝ)^n:=by
  have A:((N+n).choose n:ℝ)≤(N+1:ℝ)^n:=by exact_mod_cast Nat.choose_add_le_add_one_pow N n
  cases n with
  | zero=>norm_num [binomWeight]
  | succ n=>
    have B:((N+n).choose n:ℝ)≤(N+1:ℝ)^(n+1):=(by exact_mod_cast Nat.choose_add_le_add_one_pow N n : _ ≤ (N+1:ℝ)^n).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (1:ℝ)≤N+1) (by omega))
    unfold binomWeight at *
    simp only [Nat.succ_ne_zero,if_false,mul_one,show N+(n+1)-1=N+n by omega, Nat.add_sub_cancel]
    linarith

def small(q:ℝ)(N:ℕ):ℝ:=(N+1:ℝ)*q^(N+1)
theorem correction_bound{q:ℝ}(Q:0<q)(Q1:q<1)(N n:ℕ):
    |correction q N n|≤2*(small q N)^n:=by
  have E:n*N+n≤n*N+n^2:=by cases n with
    | zero=>simp
    | succ n=>nlinarith
  unfold correction small
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (binom_nonneg _ _),abs_of_pos (pow_pos Q _)]
  calc _≤2*(N+1:ℝ)^n*q^(n*N+n):=by
        exact mul_le_mul (binom_bound N n) (pow_le_pow_of_le_one Q.le Q1.le E) (pow_nonneg Q.le _) (by positivity)
       _=_:=by rw [show n*N+n=(N+1)*n by ring,pow_mul,mul_pow];ring

theorem correction_zero(q:ℝ)(N:ℕ):correction q N 0=1:=by simp [correction,binomWeight]
theorem correction_one(q:ℝ)(N:ℕ):correction q N 1=-(N+2:ℝ)*q^(N+1):=by
  norm_num [correction,binomWeight,Nat.choose_one_right,Nat.choose_zero_right] <;>left <;>ring

theorem small_limit{q:ℝ}(Q:0<q)(Q1:q<1):Tendsto (small q) atTop (𝓝 0):=by
  have H:=tendsto_pow_const_mul_const_pow_of_lt_one 1 Q.le Q1
  have E:Tendsto (fun n:ℕ=>(n:ℝ)*q^n) atTop (𝓝 0):=by simpa using H
  have F:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)*q^(n+1)) atTop (𝓝 0):=E.comp (tendsto_add_atTop_nat 1)
  unfold small
  simpa only [Nat.cast_add,Nat.cast_one] using F

def totalCorrection(u:ℝ)(N:ℕ):ℝ:=∑'n,correction (u^4) N n

theorem generic_tail{a:ℝ}(A:0≤a)(B:a<1){f:ℕ→ℝ}
    (H:Summable (fun n=>|f n|))(E:∀n,|f n|≤2*a^n):
    |∑'n:ℕ,f (n+2)|≤2*a^2/(1-a):=by
  have T:Summable (fun n:ℕ=>2*a^(n+2)):=(summable_nat_add_iff (f:=fun n:ℕ=>2*a^n) 2).mpr
      ((summable_geometric_of_lt_one A B).mul_left 2)
  have C:Summable (fun n:ℕ=>|f (n+2)|):=(summable_nat_add_iff 2).mpr H
  have D:Summable (fun n:ℕ=>‖f (n+2)‖):=by simpa only [Real.norm_eq_abs] using C
  calc _≤∑'n:ℕ,|f (n+2)|:=by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm D
       _≤∑'n:ℕ,2*a^(n+2):=C.tsum_le_tsum (fun n=>E (n+2)) T
       _=_:=by
          have F:(fun n:ℕ=>2*a^(n+2))=fun n:ℕ=>(2*a^2)*a^n:=by
            funext n;rw [pow_add];ring
          rw [F,tsum_mul_left,tsum_geometric_of_lt_one A B]
          ring

theorem actual_remainder_bound{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N)
    (S:small (u^4) N<1):
    |totalCorrection u N-1+(N+2:ℝ)*(u^4)^(N+1)|≤
      2*(small (u^4) N)^2/(1-small (u^4) N):=by
  have Q:0<u^4:=by positivity
  have Q1:u^4<1:=pow_lt_one₀ U.le U1 (by decide)
  have Z:0 ≤ small (u^4) N:=by unfold small;positivity
  have A:Summable (fun n=>correction (u^4) N n):=Summable.of_norm (by
      simpa [Real.norm_eq_abs] using correction_summable U U1 NN)
  have J:=A.sum_add_tsum_nat_add 2
  rw [sum_range_succ,sum_range_one,correction_zero,correction_one] at J
  have E:totalCorrection u N-1+(N+2:ℝ)*(u^4)^(N+1)=∑'n,correction (u^4) N (n+2):=by
    unfold totalCorrection
    linarith [J]
  rw [E]
  exact generic_tail Z S (correction_summable U U1 NN) (correction_bound Q Q1 N)

#print axioms correction_bound
#print axioms actual_remainder_bound
end AdS5CFT4.Localization.SchurGrand
