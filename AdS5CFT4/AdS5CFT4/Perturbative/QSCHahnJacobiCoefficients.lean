import AdS5CFT4.Perturbative.QSCHahnSymmetry
/-! # Genuine neighboring-spin relation of the actual Hahn coefficients
Do not assume a known orthogonal-polynomial recurrence. Derive
cross-spin coefficient ratios directly from the checked terminated
hypergeometric coefficient recurrence, including its zero tail and
the last boundary coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset
open scoped BigOperators

theorem c_tail(S n:ℕ)(H:S<n):coefficient S n=0:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases E:S=n
    · subst S;simp [coefficient]
    · have L:S<n:=by omega
      rw [coefficient,ih L,zero_mul,zero_mul,zero_div]

theorem c_nextSpin(S k:ℕ):((S:ℂ)+1-k)*coefficient (S+1) k=
    ((S:ℂ)+1+k)*coefficient S k:=by
  induction k with
  | zero=>simp [coefficient]
  | succ k ih=>
    have N:((k:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero k
    apply mul_right_cancel₀ (pow_ne_zero 3 N)
    push_cast
    have A:=recurrence (S+1) k
    have B:=recurrence S k
    push_cast at A
    linear_combination ((S:ℂ)-k)*A-((S:ℂ)+k+2)*B+
      ((k:ℂ)-S)*((S:ℂ)+k+2)*ih

def centerCoeff(S:ℕ):ℕ→ℂ
  | 0=> -1/2
  | k+1=>coefficient S k-((k:ℂ)+3/2)*coefficient S (k+1)

theorem center_top(S:ℕ):
    2*(2*(S:ℂ)+1)*centerCoeff S (S+1)= -((S:ℂ)+1)^2*coefficient (S+1) (S+1):=by
  have A:=c_nextSpin S S
  have B:=recurrence (S+1) S
  push_cast at B
  have C:coefficient (S+1) S=(2*(S:ℂ)+1)*coefficient S S:=by linear_combination A
  rw [centerCoeff,c_tail S (S+1) (by omega),mul_zero,sub_zero]
  have N:((S:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero S
  apply mul_right_cancel₀ N
  rw [C] at B
  linear_combination B

set_option maxHeartbeats 600000 in
theorem center_mid_succ(n j:ℕ)(L:j≤n):
    2*(2*((n:ℂ)+1)+1)*centerCoeff (n+1) (j+1)=
    -((n:ℂ)+2)^2*coefficient (n+2) (j+1)+((n:ℂ)+1)^2*coefficient n (j+1):=by
  have A:((n:ℂ)+1-j)≠0:=by exact_mod_cast (show (n:ℤ)+1-j≠0 by omega)
  have B:((n:ℂ)+j+2)≠0:=by exact_mod_cast (show n+j+2≠0 by omega)
  have Hprev:=recurrence (n+1) j
  have Hplus:=c_nextSpin (n+1) (j+1)
  have Hminus:=c_nextSpin n (j+1)
  push_cast at Hprev Hplus Hminus
  rw [centerCoeff]
  apply mul_right_cancel₀ (mul_ne_zero A B)
  linear_combination 2*(2*(n:ℂ)+3)*Hprev+
    ((n:ℂ)+2)^2*((n:ℂ)+j+2)*Hplus+
    ((n:ℂ)+1)^2*((n:ℂ)+1-j)*Hminus

theorem center_mid {S k:ℕ}(S0:0<S)(K0:0<k)(K:k≤S):
    2*(2*(S:ℂ)+1)*centerCoeff S k=
    -((S:ℂ)+1)^2*coefficient (S+1) k+(S:ℂ)^2*coefficient (S-1) k:=by
  obtain _|j:=k
  · omega
  obtain _|n:=S
  · omega
  push_cast
  simpa only [show (n:ℂ)+1+1=(n:ℂ)+2 by ring] using center_mid_succ n j (by omega)

theorem center_all {S k:ℕ}(H:0<S)(K:k≤S+1):
    2*(2*(S:ℂ)+1)*centerCoeff S k=
    -((S:ℂ)+1)^2*coefficient (S+1) k+(S:ℂ)^2*coefficient (S-1) k:=by
  by_cases Z:k=0
  · subst k;unfold centerCoeff;simp [coefficient];ring
  · by_cases L:k=S+1
    · subst k
      rw [c_tail (S-1) (S+1) (by omega),mul_zero,add_zero]
      exact center_top S
    · exact center_mid H (by omega) (by omega)

theorem partial_center(S K:ℕ)(x:ℂ):
    (x-1/2)*partialF S K x=
    ∑j∈range (K+1),centerCoeff S j*rising j x+
    coefficient S K*rising (K+1) x:=by
  induction K with
  | zero=>simp [partialF,centerCoeff,coefficient,rising] <;>ring
  | succ K ih=>
    rw [partial_succ,sum_range_succ,centerCoeff,mul_add,ih]
    rw [rising_succ (K+1)]
    push_cast
    ring

theorem f_center(S:ℕ)(x:ℂ):
    (x-1/2)*f S x=∑j∈range (S+2),centerCoeff S j*rising j x:=by
  unfold f
  rw [partial_center]
  rw [show (∑j∈range (S+2),centerCoeff S j*rising j x)=
     (∑j∈range (S+1),centerCoeff S j*rising j x)+centerCoeff S (S+1)*rising (S+1) x by rw [sum_range_succ]]
  rw [centerCoeff,c_tail S (S+1) (by omega),mul_zero,sub_zero]

theorem partial_extend {S K:ℕ}(H:S≤K)(x:ℂ):partialF S K x=f S x:=by
  induction K with
  | zero=>
    have E:S=0:=by omega
    subst S
    rfl
  | succ K ih=>
    by_cases E:S=K+1
    · subst S;rfl
    · rw [partial_succ,c_tail S (K+1) (by omega),zero_mul,add_zero,ih (by omega)]

theorem true_three_term {S:ℕ}(H:0<S)(x:ℂ):
    2*(2*(S:ℂ)+1)*(x-1/2)*f S x=
    -((S:ℂ)+1)^2*f (S+1) x+(S:ℂ)^2*f (S-1) x:=by
  rw [mul_assoc,f_center,←partial_extend (S:=S-1) (K:=S+1) (by omega)]
  change 2*(2*(S:ℂ)+1)*_=
    -((S:ℂ)+1)^2*partialF (S+1) (S+1) x+(S:ℂ)^2*partialF (S-1) (S+1) x
  unfold partialF
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k K
  have E:=center_all H (by have:=mem_range.mp K;omega : k≤S+1)
  linear_combination E*rising k x

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.c_nextSpin
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.true_three_term
