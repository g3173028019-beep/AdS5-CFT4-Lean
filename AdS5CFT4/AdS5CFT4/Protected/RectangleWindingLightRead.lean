import AdS5CFT4.Protected.RectangleWindingClosed
/-! Low-charge checks of the arbitrary-winding actual measured
rectangle formula. They independently recover the maximal giant
quadratic norm and its finite rank-one exception. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding
open Finset Complex
open scoped Classical
lemma rising_one(n:ℕ):rising n 1=(n:ℂ)+1:=by
 unfold rising
 rw [Nat.factorial_succ]
 push_cast
 field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
lemma rising_two(n:ℕ):rising n 2=((n:ℂ)+1)*((n:ℂ)+2):=by
 unfold rising
 rw [show n+2=n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
 push_cast
 field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
 ring

theorem linear_light(N K:ℕ)(H:0<N):measuredPair N K 1=(N+K:ℕ):=by
 rw [exact_rectangular_winding N K 1 (by decide),Nat.min_eq_right (by omega)]
 simp [edgeWeight,rising_one]
 have E:N+K-1+1=N+K:=by omega
 exact_mod_cast E

theorem quadratic_light(N K:ℕ)(H:2≤N):
 measuredPair N K 2=2*((N:ℂ)+K)^2:=by
 rw [exact_rectangular_winding N K 2 (by decide),Nat.min_eq_right H]
 norm_num [sum_range_succ,edgeWeight,rising_two]
 have A:((N+K-1:ℕ):ℂ)=(N:ℂ)+K-1:=by
   exact_mod_cast (show ((N+K-1:ℕ):ℝ)=(N:ℝ)+K-1 by push_cast [show 1≤N+K by omega];ring)
 have B:((N+K-1-1:ℕ):ℂ)=(N:ℂ)+K-2:=by
   exact_mod_cast (show ((N+K-1-1:ℕ):ℝ)=(N:ℝ)+K-2 by push_cast [show 1≤N+K by omega,show 1≤N+K-1 by omega];ring)
 rw [A,B]
 ring

theorem rank_one_quadratic(K:ℕ):
 measuredPair 1 K 2=((K:ℂ)+1)*((K:ℂ)+2):=by
 rw [exact_rectangular_winding 1 K 2 (by decide)]
 norm_num [edgeWeight,rising_two]

#print axioms linear_light
#print axioms quadratic_light
#print axioms rank_one_quadratic
end AdS5CFT4.Protected.RectangleWinding
