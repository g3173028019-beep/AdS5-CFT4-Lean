import AdS5CFT4.Protected.HighSpinWickJets
import AdS5CFT4.Protected.HighSpinCoefficients
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Actual all-spin free complex-scalar current Wick normalization
in a noncoincident transverse-null polarization slice. Both
polarizations are genuine complex linear combinations of real
coordinates; z_plus·z_minus=2. The two insertion derivatives act
on the displacement with opposite signs. Only one cross pairing
appears for the canonically independent complex scalar and its bar;
no coincident self-contraction is inserted. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open Finset Complex
open scoped BigOperators
def crossGreen(t:ℝ)(ht:t≠0)(κ:ℂ)(a b:ℕ):ℂ:=(-1:ℂ)^b*evaluate 0 (jet zPlus a (jet zMinus b (κ • invQ t ht)))
lemma actual_cross_green(t:ℝ)(ht:t≠0)(κ:ℂ)(a b:ℕ):
    crossGreen t ht κ a b=if a=b then κ*(4:ℂ)^a*(a.factorial:ℂ)^2/(t:ℂ)^(2*(a+1)) else 0:=by
  unfold crossGreen
  rw [actual_mixed_green]
  by_cases H:a=b
  · subst b;simp only [ite_true]
    have E:(-1:ℂ)^a*(-4:ℂ)^a=(4:ℂ)^a:=by rw [←mul_pow];norm_num
    calc _=κ*((-1:ℂ)^a*(-4:ℂ)^a)*(a.factorial:ℂ)^2/(t:ℂ)^(2*(a+1)):=by ring
         _=_:=by rw [E]
  · simp [H]
/-- The separated Gaussian Wick contraction, including both independent
complex scalar legs and the original all-spin current coefficients.
Here the free two-point covariance and Gaussian statistics are the
explicit field-theory inputs, not inferred from a gravity correlator. -/
def rawWick(t:ℝ)(ht:t≠0)(κ:ℂ)(s:ℕ):ℂ:=
    ∑k∈range (s+1),∑l∈range (s+1),coef s k*coef s l*crossGreen t ht κ k (s-l)*crossGreen t ht κ (s-k) l
lemma selectedWick(t:ℝ)(ht:t≠0)(κ:ℂ)(s:ℕ):
    rawWick t ht κ s=∑k∈range (s+1),coef s k*coef s (s-k)*
      (κ*(4:ℂ)^k*(k.factorial:ℂ)^2/(t:ℂ)^(2*(k+1)))*
      (κ*(4:ℂ)^(s-k)*((s-k).factorial:ℂ)^2/(t:ℂ)^(2*(s-k+1))):=by
  unfold rawWick
  apply sum_congr rfl;intro k hk
  have K:k≤s:=Nat.le_of_lt_succ (mem_range.mp hk)
  rw [sum_eq_single (s-k)]
  · rw [actual_cross_green,actual_cross_green,show s-(s-k)=k by omega,if_pos rfl,if_pos rfl]
  · intro l hl H;rw [actual_cross_green t ht κ (s-k) l,if_neg (Ne.symm H),mul_zero]
  · intro H;exact False.elim (H (mem_range.mpr (by omega)))
lemma wick_term(t:ℝ)(κ:ℂ)(s k:ℕ)(hk:k≤s):
    coef s k*coef s (s-k)*
      (κ*(4:ℂ)^k*(k.factorial:ℂ)^2/(t:ℂ)^(2*(k+1)))*
      (κ*(4:ℂ)^(s-k)*((s-k).factorial:ℂ)^2/(t:ℂ)^(2*(s-k+1)))=
      ((-1:ℂ)^s*κ^2*(4:ℂ)^s*(s.factorial:ℂ)^2/(t:ℂ)^(2*(s+2)))*(s.choose k:ℂ)^2:=by
  have A:(-1:ℂ)^k*(-1:ℂ)^(s-k)=(-1:ℂ)^s:=by rw [←pow_add,Nat.add_sub_of_le hk]
  have B:(4:ℂ)^k*(4:ℂ)^(s-k)=(4:ℂ)^s:=by rw [←pow_add,Nat.add_sub_of_le hk]
  have C:(s.choose k:ℂ)*(k.factorial:ℂ)*((s-k).factorial:ℂ)=(s.factorial:ℂ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have D:(t:ℂ)^(2*(k+1))*(t:ℂ)^(2*(s-k+1))=(t:ℂ)^(2*(s+2)):=by rw [←pow_add];congr 1;omega
  unfold coef
  rw [Nat.choose_symm hk]
  calc _=(((-1:ℂ)^k*(-1:ℂ)^(s-k))*κ^2*((4:ℂ)^k*(4:ℂ)^(s-k))*((s.choose k:ℂ)*(k.factorial:ℂ)*((s-k).factorial:ℂ))^2/
      ((t:ℂ)^(2*(k+1))*(t:ℂ)^(2*(s-k+1))))*(s.choose k:ℂ)^2:=by ring
       _=_:=by rw [A,B,C,D]
theorem literal_allspin_Wick(t:ℝ)(ht:t≠0)(κ:ℂ)(s:ℕ):
    rawWick t ht κ s=(-1:ℂ)^s*κ^2*(4:ℂ)^s*((2*s).factorial:ℂ)/(t:ℂ)^(2*(s+2)):=by
  rw [selectedWick]
  rw [sum_congr rfl (fun k hk=>wick_term t κ s k (Nat.le_of_lt_succ (mem_range.mp hk))),←mul_sum]
  have E:(∑k∈range (s+1),(s.choose k:ℂ)^2)=((2*s).choose s:ℂ):=by exact_mod_cast Nat.sum_range_choose_sq s
  rw [E]
  have H:((2*s).choose s:ℂ)*(s.factorial:ℂ)^2=((2*s).factorial:ℂ):=by
    have N:=Nat.choose_mul_factorial_mul_factorial (n:=2*s) (k:=s) (by omega)
    rw [show 2*s-s=s by omega,Nat.mul_assoc,←pow_two] at N
    exact_mod_cast N
  calc _=(-1:ℂ)^s*κ^2*(4:ℂ)^s*(((2*s).choose s:ℂ)*(s.factorial:ℂ)^2)/(t:ℂ)^(2*(s+2)):=by ring
       _=_:=by rw [H]
/-- Hermitian phase i^s changes the raw charge-conjugation sign for
odd-spin complex-scalar currents. d counts independent adjoint
color coordinates; the canonical free scalar has κ=1/(4π²). -/
def hermitianWick(d s:ℕ)(t:ℝ)(ht:t≠0):ℂ:=(d:ℂ)*(I^s)^2*rawWick t ht (1/(4*(Real.pi:ℂ)^2)) s
theorem canonical_allspin_Wick(d s:ℕ)(t:ℝ)(ht:t≠0):
    hermitianWick d s t ht=(d:ℂ)*(4:ℂ)^s*((2*s).factorial:ℂ)/(16*(Real.pi:ℂ)^4*(t:ℂ)^(2*(s+2))):=by
  unfold hermitianWick
  rw [literal_allspin_Wick]
  have H:(I^s)^2=(-1:ℂ)^s:=by rw [←pow_mul,mul_comm,pow_mul,pow_two,Complex.I_mul_I]
  rw [H]
  have E:(-1:ℂ)^s*(-1:ℂ)^s=1:=by rw [←mul_pow];norm_num
  calc _=(d:ℂ)*((-1:ℂ)^s*(-1:ℂ)^s)*(1/(4*(Real.pi:ℂ)^2))^2*(4:ℂ)^s*((2*s).factorial:ℂ)/(t:ℂ)^(2*(s+2)):=by ring
       _=_:=by rw [E,mul_one];ring
#print axioms actual_cross_green
#print axioms literal_allspin_Wick
#print axioms canonical_allspin_Wick
end AdS5CFT4.Protected.HighSpin
