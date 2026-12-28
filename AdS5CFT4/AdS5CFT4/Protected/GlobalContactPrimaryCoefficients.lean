import AdS5CFT4.Protected.GlobalContactNullRaise
import Mathlib.Data.Nat.Choose.Basic
/-! Exact lowest-twist primary coefficients from the actual
collinear lowering factor k(Δ+k−1). The denominator is
nonzero for any physical integer Δ>0. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset Complex

def pc(d k j:ℕ):ℂ:=(-1:ℂ)^k/
 ((k.factorial:ℂ)*(j.factorial:ℂ)*rise d k*rise d j)
lemma fact_pos(n:ℕ):(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n

theorem primary_recurrence(d k j:ℕ)(hd:0<d):
 pc d (k+1) j*((k+1:ℂ)*((d:ℂ)+k))+
 pc d k (j+1)*((j+1:ℂ)*((d:ℂ)+j))=0:=by
 unfold pc
 rw [rise_succ d k,rise_succ d j,Nat.factorial_succ k,Nat.factorial_succ j,pow_succ]
 push_cast
 field_simp [fact_pos k,fact_pos j,rise_ne d k hd,rise_ne d j hd,
   show ((d:ℂ)+k)≠0 by exact_mod_cast (show d+k≠0 by omega),
   show ((d:ℂ)+j)≠0 by exact_mod_cast (show d+j≠0 by omega)] <;>ring

theorem pc_nonzero(d k j:ℕ)(hd:0<d):pc d k j≠0:=by
 unfold pc
 exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
   (fact_pos k) (fact_pos j)) (rise_ne d k hd)) (rise_ne d j hd))

theorem exchange_even(d k j:ℕ)(he:Even (k+j)):pc d k j=pc d j k:=by
 have J:(-1:ℂ)^(k+j)=1:=he.neg_one_pow
 have E:(-1:ℂ)^k=(-1:ℂ)^j:=by
   calc
     _ = (-1:ℂ)^k*((-1:ℂ)^j)^2:=by rw [←pow_mul];simp [mul_comm j 2,pow_mul]
     _ = (-1:ℂ)^(k+j)*(-1:ℂ)^j:=by rw [pow_add];ring
     _ = _:=by rw [J,one_mul]
 unfold pc;rw [E]
 congr 1;ring

lemma alternating_weight(l k:ℕ)(hk:k≤l):
 (-1:ℂ)^k/((k.factorial:ℂ)*((l-k).factorial:ℂ))=
 (-1:ℂ)^k*(l.choose k:ℂ)/(l.factorial:ℂ):=by
 have H:((l.choose k:ℂ)*(k.factorial:ℂ)*((l-k).factorial:ℂ))=(l.factorial:ℂ):=by
   exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
 field_simp [fact_pos k,fact_pos (l-k),fact_pos l]
 linear_combination -H

theorem alternating_sum(l:ℕ)(hl:0<l):
 (∑k∈range (l+1),(-1:ℂ)^k/((k.factorial:ℂ)*((l-k).factorial:ℂ)))=0:=by
 calc
 _=∑k∈range (l+1),(-1:ℂ)^k*(l.choose k:ℂ)/(l.factorial:ℂ):=by
   apply sum_congr rfl;intro k hk;exact alternating_weight l k (by simpa using hk)
 _=0:=by
   rw [←Finset.sum_div]
   have E:=add_pow (-1:ℂ) 1 l
   simp only [add_neg_cancel,zero_pow hl.ne',one_pow,mul_one] at E
   rw [←E]
   norm_num [zero_pow hl.ne']

#print axioms primary_recurrence
#print axioms exchange_even
#print axioms alternating_sum
end AdS5CFT4.Protected.GlobalContactSpin
