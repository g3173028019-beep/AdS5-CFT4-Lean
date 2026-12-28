import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! Four-dimensional free scalar conserved-current coefficients.
The Thomas divergence of each (k,l) derivative product will leave
k² and l² cross-derivative rows. Their exact cancellation follows
from a single all-spin binomial recurrence with no spectral ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open Finset
open scoped BigOperators
def coef(s k:ℕ):ℂ:=(-1:ℂ)^k*(s.choose k:ℂ)^2
lemma choose_balance(s k:ℕ)(hk:k<s):(k+1)*s.choose (k+1)=(s-k)*s.choose k:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  have A:=Nat.add_one_mul_choose_eq n k
  have B:=Nat.choose_mul_succ_eq n k
  calc _=(n+1)*n.choose k:=by rw [mul_comm,←A]
       _=(n.choose k)*(n+1):=by ring
       _=_:=by rw [B,mul_comm]
lemma coefficient_recurrence(s k:ℕ)(hk:k<s):
    ((k:ℂ)+1)^2*coef s (k+1)+((s-k:ℕ):ℂ)^2*coef s k=0:=by
  have E:((k:ℂ)+1)*(s.choose (k+1):ℂ)=((s-k:ℕ):ℂ)*(s.choose k:ℂ):=by exact_mod_cast choose_balance s k hk
  unfold coef
  rw [pow_succ (-1:ℂ) k]
  calc _=(-1:ℂ)^k*((((s-k:ℕ):ℂ)*(s.choose k:ℂ))^2-(((k:ℂ)+1)*(s.choose (k+1):ℂ))^2):=by ring
       _=0:=by rw [E,sub_self,mul_zero]
/-- The entire Thomas-divergence sum vanishes for an arbitrary
cross-derivative family P, hence can be instantiated by the actual
spacetime derivative products. -/
theorem cancellation {V:Type*}[AddCommGroup V][Module ℂ V](s:ℕ)(P:ℕ→ℕ→V):
    (∑k∈range (s+1),coef s k • (((k:ℂ)^2) • P (k-1) (s-k)+(((s-k:ℕ):ℂ)^2) • P k (s-k-1)))=0:=by
  simp_rw [smul_add,smul_smul,sum_add_distrib]
  rw [sum_range_succ',sum_range_succ]
  simp only [Nat.cast_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_smul,add_zero,zero_add,Nat.sub_self]
  rw [←sum_add_distrib]
  apply sum_eq_zero;intro k hk
  have H:k<s:=mem_range.mp hk
  have E:s-(k+1)=s-k-1:=by omega
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,E]
  rw [←add_smul]
  have R:coef s (k+1)*((k:ℂ)+1)^2+coef s k*((s-k:ℕ):ℂ)^2=0:=by
    rw [mul_comm (coef s (k+1)),mul_comm (coef s k),coefficient_recurrence s k H]
  rw [R,zero_smul]
#print axioms coefficient_recurrence
#print axioms cancellation
end AdS5CFT4.Protected.HighSpin
