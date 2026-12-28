import Mathlib
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set Finset
open scoped Topology

def odd(k:ℕ):ℝ:=2*(k:ℝ)+1
def q(t:ℝ)(n:ℕ):ℝ:=exp (-((n:ℝ)+1)*t)
def qOdd(t:ℝ)(k:ℕ):ℝ:=exp (-odd k*t)
def modeLog(t:ℝ)(n:ℕ):ℝ:=log (1+q t n)-log (1-q t n)
def pairTerm(t:ℝ)(k n:ℕ):ℝ:=(q t n)^(2*k+1)/odd k
def rowValue(t:ℝ)(k:ℕ):ℝ:=1/(odd k*(exp (odd k*t)-1))
def scaled(t:ℝ)(k:ℕ):ℝ:=t*rowValue t k
lemma odd_pos(k:ℕ):0<odd k:=by unfold odd;positivity
lemma q_range(t:ℝ)(ht:0<t)(n:ℕ):0<q t n∧q t n<1:=by
 unfold q;exact ⟨exp_pos _,exp_lt_one_iff.2 (by nlinarith [show 0≤(n:ℝ) by positivity])⟩
lemma qOdd_range(t:ℝ)(ht:0<t)(k:ℕ):0<qOdd t k∧qOdd t k<1:=by
 unfold qOdd;exact ⟨exp_pos _,exp_lt_one_iff.2 (by linarith [mul_pos (odd_pos k) ht])⟩
lemma pair_nonneg(t:ℝ)(k n:ℕ):0≤pairTerm t k n:=by unfold pairTerm q;positivity [odd_pos k]
lemma pair_swap(t:ℝ)(k n:ℕ):pairTerm t k n=(qOdd t k/odd k)*(qOdd t k)^n:=by
 have J:(q t n)^(2*k+1)=(qOdd t k)^(n+1):=by
  unfold q qOdd odd;rw [←exp_nat_mul,←exp_nat_mul];congr 1;push_cast;ring
 rw [pairTerm,J,pow_succ];ring

lemma true_row_sum(t:ℝ)(ht:0<t)(k:ℕ):HasSum (pairTerm t k) (rowValue t k):=by
 have H:=((hasSum_geometric_of_lt_one (qOdd_range t ht k).1.le (qOdd_range t ht k).2).mul_left (qOdd t k/odd k))
 convert H using 1
 · funext n;exact pair_swap t k n
 · have D:0<exp (odd k*t)-1:=sub_pos.mpr (one_lt_exp_iff.2 (mul_pos (odd_pos k) ht))
   unfold rowValue qOdd;rw [show -odd k*t= -(odd k*t) by ring,exp_neg]
   field_simp [(odd_pos k).ne',D.ne',exp_ne_zero] <;>ring
lemma true_column_sum(t:ℝ)(ht:0<t)(n:ℕ):HasSum (fun k=>pairTerm t k n) (modeLog t n/2):=by
 have H:|q t n|<1:=by rw [abs_of_pos (q_range t ht n).1];exact (q_range t ht n).2
 have E:=(Real.hasSum_log_sub_log_of_abs_lt_one H).div_const 2
 convert E using 1
 · funext k;unfold pairTerm odd;push_cast;ring
 · rfl
lemma row_pos(t:ℝ)(ht:0<t)(k:ℕ):0<rowValue t k:=by
 unfold rowValue
 exact one_div_pos.2 (mul_pos (odd_pos k) (sub_pos.mpr (one_lt_exp_iff.2 (mul_pos (odd_pos k) ht))))
lemma scaled_bounds(t:ℝ)(ht:0<t)(k:ℕ):0 ≤ scaled t k∧scaled t k≤1/(odd k)^2:=by
 refine ⟨(mul_pos ht (row_pos t ht k)).le,?_⟩
 unfold scaled rowValue;rw [mul_one_div]
 have O:=odd_pos k
 have D:0<exp (odd k*t)-1:=sub_pos.mpr (one_lt_exp_iff.2 (mul_pos O ht))
 apply (div_le_div_iff₀ (mul_pos O D) (by positivity)).2
 have E:odd k*t≤exp (odd k*t)-1:=by linarith [add_one_le_exp (odd k*t)]
 calc t*(odd k)^2=odd k*(odd k*t):=by ring
      _≤odd k*(exp (odd k*t)-1):=mul_le_mul_of_nonneg_left E O.le
      _=1*(odd k*(exp (odd k*t)-1)):=by ring
lemma odd_Basel:HasSum (fun k:ℕ=>1/(odd k)^2) (π^2/8):=by
 let f:=fun n:ℕ=>1/(n:ℝ)^2
 have E:=hasSum_zeta_two.mul_left (1/4:ℝ)
 have eqn(n:ℕ):(1/4:ℝ)*(1/(n:ℝ)^2)=f (2*n):=by dsimp [f];push_cast;ring
 rw [funext eqn] at E
 have O:Summable fun n:ℕ=>f (2*n+1):=hasSum_zeta_two.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
 have A:=(E.even_add_odd (f:=f) O.hasSum).unique hasSum_zeta_two
 have D:∑' n:ℕ,f (2*n+1)=π^2/8:=by linarith
 have T:=O.hasSum;rw [D] at T;simpa [f,odd] using T
lemma row_summable(t:ℝ)(ht:0<t):Summable (rowValue t):=by
 apply Summable.of_nonneg_of_le (fun k=>(row_pos t ht k).le) _ (odd_Basel.summable.mul_left t⁻¹)
 intro k
 have E:=mul_le_mul_of_nonneg_left (scaled_bounds t ht k).2 (inv_nonneg.2 ht.le)
 simpa [scaled,←mul_assoc,ht.ne'] using E
lemma pair_sum(t:ℝ)(ht:0<t):Summable (fun p:ℕ×ℕ=>pairTerm t p.1 p.2):=by
 apply (summable_prod_of_nonneg (fun p=>pair_nonneg t p.1 p.2)).2
 refine ⟨fun k=>(true_row_sum t ht k).summable,?_⟩
 simp_rw [(true_row_sum t ht _).tsum_eq]
 exact row_summable t ht
#print axioms true_row_sum
#print axioms true_column_sum
#print axioms odd_Basel
#print axioms pair_sum
end AdS5CFT4.Protected.IIBOscillatorHagedorn
