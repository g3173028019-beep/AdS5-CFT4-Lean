import AdS5CFT4.Localization.GapExchangeFlux
/-! # Actual all-rank exchange derivative equals the diagonal Gram square sum
The two directional Gram fluxes have the same discrete divergence.
Summing along the top occupied row telescopes the other direction;
the corner flux is precisely 2t times the diagonal Gram product.
This proves the rank-independent identity directly from measured
Hermite recurrences, without any Laguerre-series fitting.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.GapRank

theorem boundary_step(n:ℕ)(t:ℝ):
    boundary (n+1) t=boundary n t+flux (n+1) (n+1) t+flux n (n+1) t:=by
  have H:(∑j∈range (n+2),(flux (n+1) j t-flux n j t))=
      ∑j∈range (n+2),(flux j (n+1) t-prev (fun a↦flux a (n+1) t) j):=by
    apply sum_congr rfl
    intro j _
    exact flux_divergence (n+1) j t
  rw [telescope,sum_sub_distrib,sum_range_succ (f:=fun j↦flux n j t)] at H
  change boundary (n+1) t-(boundary n t+flux n (n+1) t)=flux (n+1) (n+1) t at H
  linarith

theorem diagonal_flux(n:ℕ)(t:ℝ):
    flux n n t+prev (fun a↦flux a n t) n=2*t*q n n t:=by
  cases n with
  | zero=>
    unfold flux q
    simp only [prev,add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    rw [gram_raise 0 0 t,gram_raise 0 0 (-t)]
    simp <;>ring
  | succ n=>
    simp only [prev,flux,q,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [gram_raise (n+1) (n+1) t,gram_raise (n+1) (n+1) (-t)]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show g (n+1) n t=g n (n+1) t by exact hermiteGram_comm _ _ _,show g (n+1) n (-t)=g n (n+1) (-t) by exact hermiteGram_comm _ _ _]
    have P:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [P,show (n:ℝ)+1≠0 by positivity] <;>ring

theorem boundary_diagonal(n:ℕ)(t:ℝ):
    boundary n t=2*t*(∑j∈range (n+1),q j j t):=by
  induction n with
  | zero=>
    change (∑ j∈range 1,flux 0 j t)=2*t*(∑ j∈range 1,q j j t)
    simp only [sum_range_one]
    have H:=diagonal_flux 0 t
    simpa only [prev,add_zero] using H
  | succ n ih=>
    rw [boundary_step,ih]
    rw [sum_range_succ (f:=fun j↦q j j t) (n:=n+1)]
    have H:=diagonal_flux (n+1) t
    simp only [prev] at H
    linarith

theorem exchange_derivative_diagonal(n:ℕ)(t:ℝ):
    HasDerivAt (exchange (n+1)) (2*t*(∑j∈range (n+1),q j j t)) t:=by
  rw [←boundary_diagonal]
  exact exchange_deriv n t
#print axioms exchange_derivative_diagonal
end AdS5CFT4.Localization.GapRank
