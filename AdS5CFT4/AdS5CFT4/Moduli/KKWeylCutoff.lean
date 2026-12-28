import AdS5CFT4.Moduli.KKWeylLevel
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
/-! Outer KK cutoff at level P. This must not be conflated with the
meromorphic spectral zeta of the continuous eigenvalues of ONE AdS field.
We reproduce Eq. (6.8) of arXiv:1410.3273: remove the P-dependent polynomial
terms of the *full* tower cutoff p=2..P, with omitted doubleton. The paper
motivates the prescription by common energy cutoff for the entire spectrum;
the full ten-dimensional operator prescription for general backgrounds
is not a theorem here. We explicitly contrast the ordinary Riemann zeta
of the KK LEVEL p, which would give a different number. -/
namespace AdS5CFT4.Moduli.KKWeyl
open scoped BigOperators

/-- n physical levels, maximum KK level P=n+1. -/
def cutoff (k:Coeff)(n:ℕ):ℚ :=
  ∑ j ∈ Finset.range n, levelCoeff k (j+2)

theorem cutoffLinear (k:Coeff)(b:ℚ)
    (h:∀ p:ℕ,2≤p→levelCoeff k p=b*p)(n:ℕ):
    cutoff k n=b*(((n:ℚ)+1)*((n:ℚ)+2)-2)/2:=by
  induction n with
  | zero => norm_num [cutoff]
  | succ n ih =>
    rw [cutoff,Finset.sum_range_succ,←cutoff,ih,h _ (by omega)]
    push_cast
    ring

/-- Exact polynomial subtraction in the physical upper level P. -/
def subtracted (k:Coeff)(b:ℚ)(n:ℕ):ℚ:=
  cutoff k n-b*(((n:ℚ)+1)*((n:ℚ)+2))/2

theorem cutoffFinite (k:Coeff)(b:ℚ)
    (h:∀ p:ℕ,2≤p→levelCoeff k p=b*p)(n:ℕ):
    subtracted k b n= -b:=by
  rw [subtracted,cutoffLinear k b h]
  ring

theorem physical_one_loop (n:ℕ):
    subtracted aPlus (1/4) n= -(1/4) ∧
    subtracted cPlus (1/4) n= -(1/4) ∧
    subtracted energyPlus (3/16) n= -(3/16):=by
  refine ⟨cutoffFinite _ _ (fun p hp=>by rw [(all_levels hp).1];ring) n,
    cutoffFinite _ _ (fun p hp=>by rw [(all_levels hp).2.1];ring) n,
    cutoffFinite _ _ (fun p hp=>by rw [(all_levels hp).2.2.1];ring) n⟩

theorem family_one_loop (n:ℕ)(r_b:ℚ):
    subtracted (cPlusFamily r_b) (1/4) n= -(1/4):=
  cutoffFinite _ _ (fun p hp=>by rw [complete_level_c_family hp];ring) n

/-- Ordinary Riemann zeta continuation of the *level weights* p,
instead of the preceding outer KK prescription, does NOT agree. -/
theorem riemann_level_mismatch :
    (riemannZeta (-1)-1)/4=-(13:ℂ)/48 ∧ (-(13:ℂ)/48)≠ -(1/4):=by
  have hz:riemannZeta (-1)=-(1:ℂ)/12:=by
    rw [show (-1:ℂ)=-(1:ℕ) by norm_num,riemannZeta_neg_nat_eq_bernoulli]
    norm_num [bernoulli]
  rw [hz]
  constructor <;> norm_num

#print axioms physical_one_loop
#print axioms family_one_loop
#print axioms riemann_level_mismatch
end AdS5CFT4.Moduli.KKWeyl
