import AdS5CFT4.SUSY.IndexSmallFugacity
/-! Uniform control of the *entire* high-winding tail of the physical
rank-two index, not a truncation assumed to determine coefficients. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexSmall
open IndexHaar IndexCardy OneLetter Finset
lemma norm_powers {t:ℂ}(H:‖t‖≤1/2)(n:ℕ):‖t^n‖≤1:=by
  rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (by linarith)
lemma cubic_small {t:ℂ}(H:‖t‖≤1/2):‖t^3‖≤1/2:=by
  rw [norm_pow]
  have P:‖t‖^3≤(1/2:ℝ)^3:=pow_le_pow_left₀ (norm_nonneg _) H _
  linarith
lemma denominator_lower {t:ℂ}(H:‖t‖≤1/2):1/2≤‖1-t^3‖:=by
  have J:=norm_sub_norm_le (1:ℂ) (t^3)
  rw [norm_one] at J
  linarith [cubic_small H]
lemma denominator_nonzero {t:ℂ}(H:‖t‖≤1/2):1-t^3≠0:=by
  exact norm_pos_iff.mp ((by norm_num: (0:ℝ)<1/2).trans_le (denominator_lower H))
theorem letter_norm {t:ℂ}(H:‖t‖≤1/2):‖ff t‖≤40*‖t‖^2:=by
  let r:=‖t‖^2
  have R0:0≤r:=sq_nonneg _
  have R1:r≤1:=by dsimp [r];nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr (show ‖t‖≤1 by linarith))]
  have P:‖t^3‖≤r:=by rw [norm_pow];dsimp [r];nlinarith [mul_nonneg (sq_nonneg ‖t‖) (sub_nonneg.mpr (show ‖t‖≤1 by linarith))]
  have N:=numBound R0 R1 (t^3) (t^3) (fun _=>t^2) P P (fun i=>by rw [norm_pow])
  unfold ff f;rw [norm_div,norm_mul]
  have D:1/4≤‖1-t^3‖*‖1-t^3‖:=by nlinarith [mul_le_mul (denominator_lower H) (denominator_lower H) (by norm_num) (norm_nonneg _)]
  apply (div_le_iff₀ (by linarith:0<‖1-t^3‖*‖1-t^3‖)).mpr
  dsimp [r] at N
  nlinarith [mul_nonneg (sq_nonneg ‖t‖) (sub_nonneg.mpr D)]
def term(t:ℂ)(x:Tor 2)(n:ℕ):ℂ:=ff (t^n)*adj (n:ℤ) x/(n:ℂ)
theorem winding_norm {t:ℂ}(H:‖t‖≤1/2)(x:Tor 2){n:ℕ}(N:0<n):
    ‖term t x n‖≤200*‖t‖^(2*n):=by
  have h:‖t^n‖≤1/2:=by
    rw [norm_pow]
    have J:‖t‖^n≤‖t‖^1:=pow_le_pow_of_le_one (norm_nonneg _) (by linarith) N
    simpa using J.trans (by simpa using H)
  have K:‖adj (n:ℤ) x‖≤5:=by have Q:=adj_bound (N:=2) (n:ℤ) x;norm_num at Q;exact Q
  have L:1≤(n:ℝ):=by exact_mod_cast N
  unfold term;rw [norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<n)).mpr
  calc _≤(40*‖t^n‖^2)*5:=mul_le_mul (letter_norm h) K (norm_nonneg _) (by positivity)
       _=200*‖t‖^(2*n):=by rw [norm_pow,←pow_mul,mul_comm n 2];ring
       _≤_:=by nlinarith [mul_nonneg (pow_nonneg (norm_nonneg t) (2*n)) (sub_nonneg.mpr L)]
theorem full_summable {t:ℂ}(H:‖t‖≤1/2)(x:Tor 2):Summable (fun n:ℕ=>‖term t x n‖):=by
  have S:Summable (fun n:ℕ=>(‖t‖^2)^n):=summable_geometric_of_lt_one (sq_nonneg _) (by linarith [pow_le_pow_left₀ (norm_nonneg t) H 2])
  refine S.mul_left (200:ℝ) |>.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←pow_mul]
  by_cases h:n=0
  · simp [h,term]
  · exact winding_norm H x (Nat.pos_of_ne_zero h)
theorem high_tail {t:ℂ}(H:‖t‖≤1/2)(x:Tor 2):
    ‖∑'n:ℕ,term t x (n+4)‖≤200*‖t‖^8/(1-‖t‖^2):=by
  have R:‖t‖^2<1:=by linarith [pow_le_pow_left₀ (norm_nonneg t) H 2]
  have S:Summable (fun n:ℕ=> (200*‖t‖^8)*(‖t‖^2)^n):=(summable_geometric_of_lt_one (sq_nonneg _) R).mul_left _
  have B(n:ℕ):‖term t x (n+4)‖≤(200*‖t‖^8)*(‖t‖^2)^n:=by
    have Hn:=winding_norm H x (show 0<n+4 by omega)
    rw [←pow_mul,show 2*(n+4)=8+2*n by omega,pow_add] at *
    convert Hn using 1 <;>ring
  have T:Summable (fun n:ℕ=>‖term t x (n+4)‖):=S.of_norm_bounded (fun n=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)];exact B n)
  calc _≤∑'n:ℕ,‖term t x (n+4)‖:=norm_tsum_le_tsum_norm T
       _≤∑'n:ℕ,(200*‖t‖^8)*(‖t‖^2)^n:=T.tsum_le_tsum B S
       _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) R,div_eq_mul_inv]
#print axioms letter_norm
#print axioms full_summable
#print axioms high_tail
end AdS5CFT4.SUSY.IndexSmall
