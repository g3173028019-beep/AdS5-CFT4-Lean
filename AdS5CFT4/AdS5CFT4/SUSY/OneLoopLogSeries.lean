import AdS5CFT4.SUSY.OneLoopTwistCut
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Analytic logarithm and its actual Cauchy square
The infinite double series is absolutely convergent in the lightcone disk.
Its ordered-pair convolution evaluates exactly to the harmonic numbers
needed by the spin sum, not by a finite coefficient fit. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC

def H:ℕ→ℝ | 0=>0 | n+1=>H n+1/(n+1:ℝ)
def c1 (n:ℕ):ℝ:=1/(n:ℝ)
def c2 (n:ℕ):ℝ:=2*H (n-1)/(n:ℝ)
def seq (c:ℕ→ℝ)(z:ℝ)(n:ℕ):=z^n*c n
def shifted (c:ℕ→ℝ)(k n:ℕ):ℝ:=if k≤n then c (n-k) else 0
def L (z:ℝ):= -log (1-z)

theorem H_sum (n:ℕ):H n=∑j∈range n,1/(j+1:ℝ):=by
  induction n with
  | zero=>simp [H]
  | succ n ih=>rw [sum_range_succ,H,ih]

theorem original_H (n:ℕ):H (n+3)=harmonic n+3/2:=by
  induction n with
  | zero=>norm_num [H,harmonic]
  | succ n ih=>rw [show n+1+3=(n+3)+1 by omega,H,ih,harmonic];push_cast;ring

theorem lin {z:ℝ}(p:0≤z)(h:z<1):HasSum (seq c1 z) (L z):=by
  rw [←hasSum_nat_add_iff' 1]
  simp only [sum_range_one,seq,c1,Nat.cast_zero,div_zero,mul_zero,sub_zero]
  apply (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg p])).congr_fun
  intro n;push_cast;ring

theorem convolution (n:ℕ):∑j∈range (n+1),1/((j+1:ℝ)*((n-j:ℕ)+1))=2*H (n+1)/(n+2:ℝ):=by
  have P (j:ℕ)(J:j∈range (n+1)):1/((j+1:ℝ)*((n-j:ℕ)+1))=
        (1/(n+2:ℝ))*(1/(j+1:ℝ)+1/((n-j:ℕ)+1)):=by
    have k:j≤n:=by simpa using J
    field_simp;rw [Nat.cast_sub k];ring
  rw [sum_congr rfl P,←mul_sum,sum_add_distrib]
  have T:∑j∈range (n+1),1/((n-j:ℕ)+1:ℝ)=∑j∈range (n+1),1/(j+1:ℝ):=by
    simpa using (sum_range_reflect (fun j:ℕ↦1/(j+1:ℝ)) (n+1))
  rw [T,←H_sum];ring

theorem square {z:ℝ}(p:0≤z)(h:z<1):HasSum (seq c2 z) ((L z)^2):=by
  let g:=fun n:ℕ↦z^(n+1)/(n+1:ℝ)
  have A:HasSum g (L z):=hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg p])
  have B:Summable (fun n↦‖g n‖):=A.summable.congr (fun n↦by rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g;positivity)])
  have K:=hasSum_sum_range_mul_of_summable_norm B B
  rw [A.tsum_eq,←sq] at K
  rw [←hasSum_nat_add_iff' 2,show ∑j∈range 2,seq c2 z j=0 by norm_num [sum_range_succ,seq,c2,H],sub_zero]
  apply K.congr_fun;intro n
  have e (j:ℕ)(J:j∈range (n+1)):g j*g (n-j)= z^(n+2)*(1/((j+1:ℝ)*((n-j:ℕ)+1))):=by
    have k:j≤n:=by simpa using J
    unfold g;rw [show n+2=(j+1)+(n-j+1) by omega,pow_add];field_simp <;>ring
  rw [sum_congr rfl e,←mul_sum,convolution];simp [seq,c2,div_eq_mul_inv,mul_assoc]

theorem translate {c:ℕ→ℝ}{z s:ℝ}(K:HasSum (seq c z) s)(k:ℕ):
    HasSum (seq (shifted c k) z) (z^k*s):=by
  rw [←hasSum_nat_add_iff' k]
  have E:∑i∈range k,seq (shifted c k) z i=0:=sum_eq_zero <| fun i hi↦by simp [seq,shifted,not_le_of_gt (mem_range.mp hi)]
  rw [E,sub_zero];apply (K.mul_left (z^k)).congr_fun;intro i
  simp [seq,shifted,pow_add];ring

#print axioms square
end AdS5CFT4.SUSY.OneLoopLC
