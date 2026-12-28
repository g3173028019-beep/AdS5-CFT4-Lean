import AdS5CFT4.Perturbative.TwistTwoLadderLanden
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Literal weak two-loop source profile
  (x Li₂(x)+½Li₁(x)²)/(1−x).
The coefficient moments are found from absolutely convergent
power series, genuine finite convolution, and simple harmonic
identities. No spectral/OPE data enter this measurement. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter Finset BES
open scoped Topology

def aCoeff(s n:ℕ):ℝ:=if n=0 then 0 else 1/(n:ℝ)^s
def H1(n:ℕ):ℝ:=∑ k∈range n,1/((k:ℝ)+1)
def hsq(n:ℕ):ℝ:=∑ k∈range n,1/((k:ℝ)+1)^2
def convCoeff(n:ℕ):ℝ:=∑ k∈range (n+1),aCoeff 1 k*aCoeff 1 (n-k)

theorem a_succ(s n:ℕ):aCoeff s (n+1)=zTerm s n:=by simp [aCoeff,zTerm]
theorem a_zero(s:ℕ):aCoeff s 0=0:=by simp [aCoeff]

theorem a_bound(s n:ℕ):0≤aCoeff s n ∧ aCoeff s n≤1:=by
  cases n with
  | zero=>simp [aCoeff]
  | succ n=>rw [a_succ];exact zUnit s n

theorem a_summable(s:ℕ){x:ℝ}(P:|x|<1):
    Summable (fun n:ℕ=>‖x^n*aCoeff s n‖):=by
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) _ (summable_geometric_of_lt_one (abs_nonneg _) P)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (a_bound s n).1]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (a_bound s n).2

theorem actual_li_series(s:ℕ){x:ℝ}(P:|x|<1):
    HasSum (fun n:ℕ=>x^n*aCoeff s n) (Li s x):=by
  have E:Summable (fun n:ℕ=>x^n*aCoeff s n):=(a_summable s P).of_norm
  have V:∑' n:ℕ,x^n*aCoeff s n=Li s x:=by
    rw [E.tsum_eq_zero_add,a_zero,mul_zero,zero_add]
    unfold Li
    simp_rw [a_succ]
  rw [←V]
  exact E.hasSum

theorem conv_formula(n:ℕ):
    convCoeff (n+1)=2*H1 n/((n:ℝ)+1):=by
  unfold convCoeff
  rw [sum_range_succ,sum_range_succ']
  simp only [a_zero,zero_mul,mul_zero,add_zero,zero_add,Nat.sub_self]
  have S(k:ℕ)(K:k∈range n):
      aCoeff 1 (k+1)*aCoeff 1 (n+1-(k+1))=
        (1/((k:ℝ)+1)+1/((n-k:ℕ):ℝ))/((n:ℝ)+1):=by
    have L:k<n:=mem_range.mp K
    rw [show n+1-(k+1)=n-k by omega]
    simp [aCoeff,show n-k≠0 by omega]
    rw [Nat.cast_sub L.le]
    have N:(k:ℝ)<n:=by exact_mod_cast L
    field_simp [show (n:ℝ)-(k:ℝ)≠0 by linarith,show (k:ℝ)+1≠0 by positivity,show (n:ℝ)+1≠0 by positivity]
    <;> ring
  rw [sum_congr rfl S,←sum_div,sum_add_distrib]
  have E:(∑ k∈range n,1/((n-k:ℕ):ℝ))=H1 n:=by
    rw [H1,←sum_range_reflect (fun k=>1/((k:ℝ)+1)) n]
    apply sum_congr rfl
    intro k K
    have L:=mem_range.mp K
    congr 1
    exact_mod_cast (show n-k=n-1-k+1 by omega)
  rw [E,H1];ring

theorem actual_square_series{x:ℝ}(P:|x|<1):
    HasSum (fun n:ℕ=>x^n*convCoeff n) ((Li 1 x)^2):=by
  have A:=actual_li_series 1 P
  have E:=hasSum_sum_range_mul_of_summable_norm (a_summable 1 P) (a_summable 1 P)
  rw [A.tsum_eq] at E
  rw [pow_two]
  convert E using 1
  funext n
  unfold convCoeff
  rw [mul_sum]
  apply sum_congr rfl
  intro k K
  have L:k≤n:=by have :=mem_range.mp K;omega
  rw [show x^n=x^k*x^(n-k) by rw [←pow_add,Nat.add_sub_of_le L]]
  ring

-- Real measured coefficient of x Li₂ and half of Li₁².
def sourceNumerator(n:ℕ):ℝ:=(if n=0 then 0 else aCoeff 2 (n-1))+(convCoeff n)/2
def sourceCoeff(n:ℕ):ℝ:=∑ k∈range (n+1),sourceNumerator k

theorem source_coeff_zero:sourceCoeff 0=0:=by simp [sourceCoeff,sourceNumerator,convCoeff,a_zero]

theorem source_coeff_step(n:ℕ):
    sourceCoeff (n+1)=sourceCoeff n+aCoeff 2 n+H1 n/((n:ℝ)+1):=by
  rw [sourceCoeff,sum_range_succ,←sourceCoeff,sourceNumerator,if_neg (Nat.succ_ne_zero n),
      Nat.succ_sub_one,conv_formula]
  ring

theorem source_moments_exact(n:ℕ):
    sourceCoeff (n+1)=(H1 (n+1)^2+hsq (n+1))/2-1/((n:ℝ)+1)^2:=by
  induction n with
  | zero=>simp [source_coeff_step,source_coeff_zero,a_zero,H1,hsq]
  | succ n IH=>
    rw [source_coeff_step,IH,a_succ]
    have A:H1 (n+1+1)=H1 (n+1)+1/(((n+1:ℕ):ℝ)+1):=by simp [H1,sum_range_succ]
    have B:hsq (n+1+1)=hsq (n+1)+1/(((n+1:ℕ):ℝ)+1)^2:=by simp [hsq,sum_range_succ]
    rw [A,B] -- use exact square and elementary increments
    push_cast
    unfold zTerm
    push_cast
    simp only [one_div,←inv_pow]
    ring

def shifted2(n:ℕ):ℝ:=if n=0 then 0 else aCoeff 2 (n-1)
theorem shifted_series{x:ℝ}(X:0≤x)(P:x<1):
    HasSum (fun n:ℕ=>x^n*shifted2 n) (x*Li 2 x):=by
  have S:Summable (fun n:ℕ=>x^n*shifted2 n):=by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one X P)
    · intro n;unfold shifted2;split_ifs <;> positivity [ (a_bound 2 (n-1)).1 ]
    · intro n;unfold shifted2;split_ifs
      · simp [pow_nonneg X]
      · exact mul_le_of_le_one_right (pow_nonneg X _) (a_bound 2 (n-1)).2
  have E:∑' n:ℕ,x^n*shifted2 n=x*Li 2 x:=by
    rw [S.tsum_eq_zero_add]
    simp only [shifted2,ite_true,zero_mul,mul_zero,zero_add,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    simp_rw [pow_succ',mul_assoc]
    rw [tsum_mul_left,(actual_li_series 2 (by rwa [abs_of_nonneg X])).tsum_eq]
  rw [←E]
  exact S.hasSum

theorem source_numerator_series{x:ℝ}(X:0≤x)(P:x<1):
    HasSum (fun n:ℕ=>x^n*sourceNumerator n) (x*Li 2 x+(Li 1 x)^2/2):=by
  have A:=shifted_series X P
  have B:=actual_square_series (x:=x) (by rwa [abs_of_nonneg X])
  convert A.add (B.mul_right (1/2)) using 1
  · funext n;unfold sourceNumerator shifted2;ring
  · ring

theorem source_numerator_nonneg(n:ℕ):0≤sourceNumerator n:=by
  unfold sourceNumerator convCoeff
  exact add_nonneg (by split_ifs <;> positivity [(a_bound 2 (n-1)).1])
    (div_nonneg (sum_nonneg (fun k _=>mul_nonneg (a_bound 1 k).1 (a_bound 1 (n-k)).1)) (by norm_num))

theorem actual_source_series{x:ℝ}(X:0≤x)(P:x<1):
    HasSum (fun n:ℕ=>x^n*sourceCoeff n) ((x*Li 2 x+(Li 1 x)^2/2)/(1-x)):=by
  have A:=source_numerator_series X P
  have N:Summable (fun n:ℕ=>‖x^n*sourceNumerator n‖):=by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg X _) (source_numerator_nonneg _))] using A.summable
  have G:Summable (fun n:ℕ=>‖x^n‖):=by
    simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg X _)] using summable_geometric_of_lt_one X P
  have E:=hasSum_sum_range_mul_of_summable_norm N G
  rw [A.tsum_eq,(hasSum_geometric_of_lt_one X P).tsum_eq] at E
  rw [div_eq_mul_inv]
  convert E using 1
  funext n
  unfold sourceCoeff
  rw [mul_sum]
  apply sum_congr rfl
  intro k K
  have L:k≤n:=by have :=mem_range.mp K;omega
  rw [show x^n=x^k*x^(n-k) by rw [←pow_add,Nat.add_sub_of_le L]]
  ring

#print axioms actual_source_series
#print axioms conv_formula
#print axioms source_moments_exact
end AdS5CFT4.Perturbative.KonishiLadder
