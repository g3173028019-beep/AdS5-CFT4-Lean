import AdS5CFT4.Localization.AnnularWilsonModes
/-! # The explicit modified Bessel series for the positive angular modes
The coefficient of T^d in exp[u(T+T^-1)] is derived from the actual
binomial Laurent coefficients and a reindexing of the surviving
nonnegative powers d+2j. No Bessel transform is postulated. -/
noncomputable section
open Finset Filter LaurentPolynomial Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular

theorem walk_binomial_sum(p d:ℕ):
    walk p (d:ℤ)=∑k∈range (p+1),if (k:ℤ)-(↑(p-k):ℤ)=d then (p.choose k:ℝ) else 0:=by
  rw [walk_coeff]
  unfold circleVariable
  rw [add_pow]
  have E(k:ℕ):((T (1:ℤ):LaurentPolynomial ℝ)^k)*T (-1)^(p-k)*((p.choose k:ℕ):LaurentPolynomial ℝ)=
      AddMonoidAlgebra.single ((k:ℤ)-(↑(p-k):ℤ)) (p.choose k:ℝ):=by
    rw [T_pow,T_pow,←T_add]
    have H:((p.choose k:ℕ):LaurentPolynomial ℝ)=C (p.choose k:ℝ):=by simp
    rw [H,mul_comm,←single_eq_C_mul_T]
    congr 1
    ring
  simp_rw [E,AddMonoidAlgebra.coeff_sum]
  have Q:=Finsupp.finsetSum_apply (range (p+1)) (fun k:ℕ↦(AddMonoidAlgebra.single ((k:ℤ)-(↑(p-k):ℤ)) (p.choose k:ℝ):LaurentPolynomial ℝ).coeff) (d:ℤ)
  rw [Q]
  simp_rw [AddMonoidAlgebra.coeff_single_apply]

theorem walk_matching(d j:ℕ):
    walk (d+2*j) (d:ℤ)=((d+2*j).choose j:ℝ):=by
  rw [walk_binomial_sum,sum_eq_single (d+j)]
  · rw [if_pos (by omega)]
    rw [←Nat.choose_symm (n:=d+2*j) (k:=j) (by omega),show d+2*j-j=d+j by omega]
  · intro k K E
    rw [if_neg (by have H:=mem_range.mp K;omega)]
  · intro K
    exact False.elim (K (mem_range.mpr (by omega)))

theorem walk_off_support(p d:ℕ)(H:¬∃j:ℕ,p=d+2*j):walk p (d:ℤ)=0:=by
  rw [walk_binomial_sum]
  apply sum_eq_zero
  intro k K
  rw [if_neg]
  intro E
  exact H ⟨p-k,by have J:=mem_range.mp K;omega⟩

def besselTerm(u:ℝ)(d j:ℕ):ℝ:=u^(d+2*j)/((j.factorial:ℝ)*(d+j).factorial)

def besselI(u:ℝ)(d:ℕ):ℝ:=∑'j:ℕ,besselTerm u d j

theorem matching_term(u:ℝ)(d j:ℕ):modeTerm u (d:ℤ) (d+2*j)=besselTerm u d j:=by
  rw [modeTerm,walk_matching]
  unfold expCoeff besselTerm
  have H:=Nat.choose_mul_factorial_mul_factorial (n:=d+2*j) (k:=j) (by omega)
  have J:(((d+2*j).choose j:ℝ)*(j.factorial:ℝ))*((d+j).factorial:ℝ)=((d+2*j).factorial:ℝ):=by
    exact_mod_cast (show (d+2*j).choose j*j.factorial*(d+j).factorial=(d+2*j).factorial by
      simpa only [show d+2*j-j=d+j by omega] using H)
  field_simp
  linear_combination (u^(d+2*j))*J

theorem angular_bessel(u:ℝ)(d:ℕ):angularMode u (d:ℤ)=besselI u d:=by
  let f:ℕ→ℕ:=fun j↦d+2*j
  have F:Function.Injective f:=by intro i j H;dsimp [f] at H;omega
  have S:Function.support (modeTerm u (d:ℤ))⊆Set.range f:=by
    intro p P
    by_contra H
    have W:¬∃j:ℕ,p=d+2*j:=by
      intro ⟨j,J⟩
      exact H ⟨j,J.symm⟩
    have E:modeTerm u (d:ℤ) p=0:=by rw [modeTerm,walk_off_support p d W,mul_zero]
    exact P E
  have E:=tsum_subtype_eq_of_support_subset S
  unfold angularMode besselI
  rw [←E,←(Equiv.ofInjective f F).tsum_eq]
  apply tsum_congr
  intro j
  exact matching_term u d j

theorem actual_wilson_bessel_series{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop
      (𝓝 (∑'k:ℕ,((k:ℝ)+1)*besselI u (k+1)*besselI v (k+1))):=by
  have H:=actual_wilson_mode_series U V
  unfold cylinderMode at H
  simpa only [angular_bessel] using H

#print axioms angular_bessel
#print axioms actual_wilson_bessel_series
end AdS5CFT4.Localization.Annular
