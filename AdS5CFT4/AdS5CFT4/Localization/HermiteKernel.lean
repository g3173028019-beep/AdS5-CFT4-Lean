import AdS5CFT4.Localization.WilsonConcentration

/-! # Actual Fermi projection kernel and Christoffel–Darboux boundary term
Rank-N oscillator projection in the Gaussian measure; the leakage through
its highest orbital controls connected observables in the planar limit. -/
open Real Filter Set Finset MeasureTheory Matrix Polynomial
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.HermiteKernel
open WilsonMultiplicative

def basisTerm (n : ℕ) (x y : ℝ) := hfun n x*hfun n y/(n.factorial:ℝ)
def kernel (N : ℕ) (x y : ℝ) := ∑ n∈range N,basisTerm n x y
def wedge (n : ℕ) (x y : ℝ) := hfun (n+1) x*hfun n y-hfun n x*hfun (n+1) y

private theorem raise (n : ℕ) (x : ℝ) :
    hfun (n+2) x=x*hfun (n+1) x-((n:ℝ)+1)*hfun n x := by
  rw [hfun,hermiteR_raise (n+1),hermiteR_lower n]
  simp [hfun]

theorem christoffel_darboux : ∀ (n : ℕ) (x y : ℝ),
    (x-y)*kernel (n+1) x y=wedge n x y/(n.factorial:ℝ)
  | 0,x,y => by
    simp [kernel,basisTerm,wedge,hfun,hermiteR_raise,hermiteR_zero]
  | n+1,x,y => by
    have ih := christoffel_darboux n x y
    rw [kernel,Finset.sum_range_succ,mul_add]
    change (x-y)*kernel (n+1) x y+_=_
    rw [ih,wedge,wedge,raise,raise,basisTerm,Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem kernel_fin (N : ℕ) (x y : ℝ) : kernel N x y =
    ∑ i : Fin N,hfun i x*hfun i y/(i.val.factorial:ℝ) := by
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ basisTerm i x y) N).symm

theorem kernel_symmetric (N : ℕ) (x y : ℝ) : kernel N x y=kernel N y x := by
  simp [kernel,basisTerm,mul_comm]

/-- Upper bound uniform in the occupied cutoff, from the true orbital Laguerre
polynomial. The source is in unscaled unit-variance Gaussian coordinates. -/
theorem orbital_upper (n : ℕ) (t : ℝ) :
    orbital n t ≤ exp (t^2/2)*exp ((n:ℝ)*t^2) := by
  rw [orbital_laguerre,laguerre_negative]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have small (k : ℕ) : (n.choose k:ℝ)*(t^2)^k/(k.factorial:ℝ) ≤ ((n:ℝ)*t^2)^k/(k.factorial:ℝ) := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k)
      (by positivity)) (by positivity)
  apply (Finset.sum_le_sum (fun i _ ↦ small i)).trans
  have hs := Real.summable_pow_div_factorial ((n:ℝ)*t^2)
  have hh := hs.sum_le_tsum (range (n+1)) (fun k _ ↦ by positivity)
  refine hh.trans_eq ?_
  rw [Real.exp_eq_exp_ℝ];exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

/-- Mean-value estimate usable even when the two eigenvalues coincide. -/
theorem exp_secant_sq {t : ℝ} (ht : 0≤t) (x y : ℝ) :
    (exp (t*x)-exp (t*y))^2 ≤ t^2*(x-y)^2*(exp (2*t*x)+exp (2*t*y)) := by
  wlog xy : y≤x generalizing x y
  · have e := this y x (le_of_not_ge xy)
    convert e using 1 <;> ring
  rcases xy.eq_or_lt with eq|lt
  · simp [eq]
  have D (v : ℝ) : HasDerivAt (fun z ↦ exp (t*z)) (t*exp (t*v)) v := by
    simpa only [Function.comp_def,mul_one,mul_comm] using
      (hasDerivAt_exp (t*v)).comp v ((hasDerivAt_id' v).const_mul t)
  obtain ⟨v,hv,vs⟩:=exists_hasDerivAt_eq_slope (fun z : ℝ ↦ exp (t*z)) (fun z ↦ t*exp (t*z)) lt
    (by fun_prop) (fun a _ ↦ (D a))
  have H : exp (t*x)-exp (t*y)=(x-y)*(t*exp (t*v)) := by
    field_simp [lt.ne'] at vs;linarith only [vs]
  rw [H]
  have a := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2.le ht)
  have p := pow_le_pow_left₀ (exp_pos _).le a 2
  have eq : exp (t*x)^2=exp (2*t*x) := by rw [←exp_nat_mul];push_cast;ring_nf
  rw [eq] at p
  have H2 := mul_le_mul_of_nonneg_left (p.trans (le_add_of_nonneg_right (exp_pos (2*t*y)).le))
    (mul_nonneg (sq_nonneg t) (sq_nonneg (x-y)))
  convert H2 using 1 <;> ring

#print axioms christoffel_darboux
end AdS5CFT4.Localization.HermiteKernel
