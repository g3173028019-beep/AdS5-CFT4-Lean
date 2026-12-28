import AdS5CFT4.Localization.GapGramDerivatives
/-! # Exact finite-rank exchange derivative as a Fermi boundary flux
The original real exponential Gram factors at t and −t have
opposite source derivatives. Weighted neighboring-level terms
cancel pairwise in the true finite occupied sum. This is the
exchange-channel flux, not a fitted Laguerre-square identity.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.GapRank

def q(i j:ℕ)(t:ℝ):ℝ:=g i j t*g i j (-t)/(i.factorial*j.factorial:ℝ)
def flux(i j:ℕ)(t:ℝ):ℝ:=
    (g (i+1) j t*g i j (-t)-g i j t*g (i+1) j (-t))/(i.factorial*j.factorial:ℝ)
def prev(f:ℕ→ℝ):ℕ→ℝ
|0=>0
|n+1=>f n

def exchange(N:ℕ)(t:ℝ):ℝ:=∑i∈range N,∑j∈range N,q i j t
def boundary(n:ℕ)(t:ℝ):ℝ:=∑j∈range (n+1),flux n j t

theorem telescope(f:ℕ→ℝ)(n:ℕ):
    (∑i∈range (n+1),(f i-prev f i))=f n:=by
  induction n with
  | zero=>simp [prev]
  | succ n ih=>rw [sum_range_succ,ih,prev];ring

theorem q_deriv(i j:ℕ)(t:ℝ):
    HasDerivAt (q i j) (flux i j t-prev (fun a↦flux a j t) i) t:=by
  have A:=gram_deriv i j t
  have Z:HasDerivAt (fun x:ℝ↦ -x) (-1) t:=(hasDerivAt_id' t).neg
  have B:HasDerivAt (fun x:ℝ↦g i j (-x))
      (-(g (i+1) j (-t)+(i:ℝ)*g (i-1) j (-t))) t:=by
    convert (gram_deriv i j (-t)).comp t Z using 1
    · rfl
    · ring
  apply ((A.mul B).div_const (i.factorial*j.factorial:ℝ)).congr_deriv
  cases i with
  | zero=>simp [q,flux,prev];ring
  | succ i=>
    simp only [flux,prev,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have P:(i.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero i
    have Q:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
    field_simp [P,Q,show (i:ℝ)+1≠0 by positivity] <;>ring

theorem q_symm(i j:ℕ)(t:ℝ):q i j t=q j i t:=by
  unfold q g
  rw [hermiteGram_comm i j t,hermiteGram_comm i j (-t),mul_comm (i.factorial:ℝ) (j.factorial:ℝ)]

theorem flux_divergence(i j:ℕ)(t:ℝ):
    flux i j t-prev (fun a↦flux a j t) i=
      flux j i t-prev (fun a↦flux a i t) j:=by
  exact (q_deriv i j t).unique (by
    have H:=q_deriv j i t
    rw [show q j i=q i j from funext (q_symm j i)] at H
    exact H)

theorem exchange_deriv(n:ℕ)(t:ℝ):
    HasDerivAt (exchange (n+1)) (boundary n t) t:=by
  unfold exchange boundary
  have A:HasDerivAt (fun x:ℝ↦∑i∈range (n+1),∑j∈range (n+1),q i j x)
    (∑i∈range (n+1),∑j∈range (n+1),(flux i j t-prev (fun a↦flux a j t) i)) t:=
      HasDerivAt.fun_sum (u:=range (n+1)) (fun i _↦
        HasDerivAt.fun_sum (u:=range (n+1)) (fun j _↦q_deriv i j t))
  apply A.congr_deriv
  rw [sum_comm]
  simp_rw [telescope]
#print axioms flux_divergence
#print axioms exchange_deriv
end AdS5CFT4.Localization.GapRank
