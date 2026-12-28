import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic
open Real Finset
namespace AdS5CFT4.Moduli.GiantSchurInstantonOverlap
noncomputable section
/-- r=0 symmetric row; r=J-1 antisymmetric column. -/
def w(N J r:ℕ):ℝ:=∏ k ∈ range J,((N:ℝ)+k-r)
def W(N J:ℕ):ℝ:=∑ r ∈ range J,w N J r
def sign(r:ℕ):ℝ:=(-1)^r

theorem actual_hook_factorial{N J r:ℕ}(hJN:J<N)(hr:r<J):
 w N J r=((N-1-r+J).factorial:ℝ)/(N-1-r).factorial:=by
 let n:=N-1-r
 have E:n+1=N-r:=by dsimp [n];omega
 have Y:((n.factorial:ℝ)*((n+1).ascFactorial J:ℕ))=(n+J).factorial:=by exact_mod_cast Nat.factorial_mul_ascFactorial n J
 have P:w N J r=(((n+1).ascFactorial J:ℕ):ℝ):=by
  unfold w
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro k hk
  rw [Nat.cast_add,E,Nat.cast_sub (by omega:r≤N)]
  ring
 rw [P];change (((n+1).ascFactorial J:ℕ):ℝ)=((n+J).factorial:ℝ)/n.factorial
 apply (eq_div_iff (by positivity:(n.factorial:ℝ)≠0)).mpr
 simpa only [mul_comm] using Y

lemma wpos{N J r:ℕ}(hJN:J<N)(hr:r<J):0<w N J r:=by
 unfold w
 apply prod_pos
 intro k hk
 have R:(r:ℝ)<N:=by exact_mod_cast hr.trans hJN
 have K:0≤(k:ℝ):=by positivity
 linarith
lemma Wbound{N J:ℕ}(hJ:0<J)(hJN:J<N):w N J 0≤W N J ∧ W N J≤(J:ℝ)*w N J 0:=by
 constructor
 · unfold W
   exact single_le_sum (f:=fun r=>w N J r) (fun r hr=>(wpos hJN (mem_range.mp hr)).le) (mem_range.mpr hJ)
 · unfold W
   calc
    _ ≤ ∑ r ∈ range J,w N J 0:=by
      apply sum_le_sum;intro r hr
      unfold w
      apply prod_le_prod₀
      · intro k hk
        have R:(r:ℝ)<N:=by exact_mod_cast (mem_range.mp hr).trans hJN
        have K:0≤(k:ℝ):=by positivity
        linarith
      · intro k hk
        simp only [Nat.cast_zero,sub_zero]
        linarith [Nat.cast_nonneg (α:=ℝ) r]
    _ = _:=by simp [nsmul_eq_mul]
lemma Wpos{N J:ℕ}(hJ:0<J)(hJN:J<N):0<W N J:=(wpos hJN hJ).trans_le (Wbound hJ hJN).1
lemma sign_sq(r:ℕ):sign r^2=1:=by unfold sign;rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num

/-- Actual finite Gram in the orthogonal hook basis (prior measured
Gaussian isometry and signed trace-to-hook transition supply the entries). -/
def traceSq(N J:ℕ):ℝ:=∑ r ∈ range J,sign r^2*w N J r
def cross(N J r:ℕ):ℝ:=sign r*w N J r
def overlap(N J:ℕ):ℝ:=sqrt (w N J (J-1)/W N J)
theorem actual_normalized_gram{N J:ℕ}(hJ:0<J)(hJN:J<N):
 traceSq N J=W N J ∧
 |cross N J (J-1)|/sqrt (w N J (J-1)*traceSq N J)=overlap N J:=by
 have T:traceSq N J=W N J:=by simp [traceSq,W,sign_sq]
 have p:=wpos hJN (show J-1<J by omega)
 have q:=Wpos hJ hJN
 refine ⟨T,?_⟩
 rw [T,cross,abs_mul,show |sign (J-1)|=1 by simp [sign,abs_neg_one_pow],one_mul,abs_of_pos p,overlap,sqrt_mul p.le,sqrt_div p.le]
 field_simp [(sqrt_pos.mpr p).ne',(sqrt_pos.mpr q).ne']
 nlinarith [sq_sqrt p.le]

lemma column_product(N J:ℕ):w N J (J-1)=∏ k ∈ range J,((N:ℝ)-k):=by
 unfold w
 rw [←prod_range_reflect (fun k:ℕ=>(N:ℝ)-k) J]
 apply prod_congr rfl;intro k hk
 rw [Nat.cast_sub (show k≤J-1 by have K:=mem_range.mp hk;omega)]
 ring
#print axioms actual_hook_factorial
#print axioms actual_normalized_gram
#print axioms column_product
end
end AdS5CFT4.Moduli.GiantSchurInstantonOverlap
