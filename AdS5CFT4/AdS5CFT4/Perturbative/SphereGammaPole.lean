import AdS5CFT4.Perturbative.SphereKobaNielsenHolomorphic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The actual Gamma factors in the meromorphically extended
sphere amplitude have the following pole coefficient at each
nonpositive integer. All limits use punctured complex
neighborhoods; the value of the totalized Gamma at the pole
is never evaluated as a finite amplitude. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Complex Filter Finset Set
open scoped Topology

def puncturedGamma(n:ℕ)(w:ℂ):ℂ:=w*Gamma (w-n)

theorem gamma_pole(n:ℕ):
    Tendsto (puncturedGamma n) (𝓝[≠] (0:ℂ))
       (𝓝 ((-1:ℂ)^n/(n.factorial:ℂ))):=by
  induction n with
  | zero =>
    have V:puncturedGamma 0=(fun w:ℂ=>w*Gamma w):=by funext w;simp [puncturedGamma]
    rw [V]
    simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have E:Tendsto (fun w:ℂ=>w-(n+1:ℕ)) (𝓝[≠] 0) (𝓝 (-(n+1:ℕ):ℂ)):=by
      have C0:Continuous (fun w:ℂ=>w-(n+1:ℕ)):=by fun_prop
      have C1:=tendsto_nhdsWithin_of_tendsto_nhds (s:=({0}ᶜ:Set ℂ)) (C0.tendsto (0:ℂ))
      simpa only [zero_sub] using C1
    have N:(-((n+1:ℕ):ℂ))≠0:=by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have J:=ih.div E N
    have A:∀ᶠ w:ℂ in 𝓝[≠] 0,w-(n+1:ℕ)≠0:=E.eventually_ne N
    have B: (fun w=>puncturedGamma (n+1) w) =ᶠ[𝓝[≠] 0] (fun w=>puncturedGamma n w/(w-(n+1:ℕ))):=by
      filter_upwards [A] with w hw
      have R:=Gamma_add_one (w-(n+1:ℕ)) hw
      rw [show w-(n+1:ℕ)+1=w-n by push_cast;ring] at R
      unfold puncturedGamma
      rw [R]
      exact (eq_div_iff hw).2 (by ring)
    have C:((-1:ℂ)^n/(n.factorial:ℂ))/(-((n+1:ℕ):ℂ))=
        (-1:ℂ)^(n+1)/((n+1).factorial:ℂ):=by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      rw [div_div,show (n.factorial:ℂ)*(-(↑n+1))= -((↑n+1)*(n.factorial:ℂ)) by ring,div_neg]
      ring
    rw [C] at J
    exact J.congr' B.symm

def diskPolynomial(n:ℕ)(b:ℂ):ℂ:=∏j∈range n,(b-(j+1:ℕ))

theorem diskPolynomial_succ(n:ℕ)(b:ℂ):
    diskPolynomial (n+1) b=diskPolynomial n b*(b-(n+1:ℕ)):=by
  unfold diskPolynomial
  exact prod_range_succ _ _

theorem noninteger_shift(b:ℝ)(hb:0<b)(hB:b<1)(n m:ℕ):
    (b:ℂ)-n≠-m:=by
  intro E
  have H:=congrArg Complex.re E
  simp at H
  by_cases h:n≤m
  · have J:(n:ℝ)≤m:=by exact_mod_cast h
    linarith
  · have J:(m+1:ℕ)≤n:=by omega
    have K:((m+1:ℕ):ℝ)≤n:=by exact_mod_cast J
    push_cast at K
    linarith

theorem shifted_gamma_nonzero(b:ℝ)(hb:0<b)(hB:b<1)(n:ℕ):
    Gamma ((b:ℂ)-n)≠0:=Gamma_ne_zero (noninteger_shift b hb hB n)

theorem shifted_gamma_product(b:ℝ)(hb:0<b)(hB:b<1)(n:ℕ):
    Gamma (b:ℂ)=Gamma ((b:ℂ)-n)*diskPolynomial n b:=by
  induction n with
  | zero => simp [diskPolynomial]
  | succ n ih =>
    have R:=Gamma_add_one ((b:ℂ)-(n+1:ℕ)) (by simpa using noninteger_shift b hb hB (n+1) 0)
    rw [show (b:ℂ)-(n+1:ℕ)+1=(b:ℂ)-n by push_cast;ring] at R
    rw [ih,R,diskPolynomial_succ]
    ring

theorem positive_gamma_product(b:ℝ)(hb:0<b)(hB:b<1)(n:ℕ):
    Gamma (1+(n:ℂ)-b)=Gamma (1-(b:ℂ))*(-1:ℂ)^n*diskPolynomial n b:=by
  induction n with
  | zero => simp [diskPolynomial]
  | succ n ih =>
    have N:(1+(n:ℂ)-b)≠0:=by
      intro E
      have H:=congrArg Complex.re E
      simp at H
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have R:=Gamma_add_one (1+(n:ℂ)-b) N
    rw [show 1+(n:ℂ)-b+1=1+((n+1:ℕ):ℂ)-b by push_cast;ring] at R
    rw [R,ih,pow_succ,diskPolynomial_succ]
    push_cast
    ring
#print axioms gamma_pole
#print axioms shifted_gamma_product
#print axioms positive_gamma_product
end AdS5CFT4.Perturbative.Sphere
