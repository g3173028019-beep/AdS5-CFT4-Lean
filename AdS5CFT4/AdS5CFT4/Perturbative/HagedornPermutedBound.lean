import AdS5CFT4.Perturbative.HagedornTwoSiteTrace
import Mathlib.Analysis.InnerProductSpace.Basic
/-! # Uniform absolute bound for the *permuted* two-site thermal trace

Physical inputs are the free on-shell letter basis (twice-energy a
positive integer ≥2), the positive self-adjoint one-loop D₂ with
orthogonal decomposition h(j)P_j, and graded site permutation commuting
with D₂ (the eigenvalue of P is (-1)^j). In a letter pair basis,
D₂^{1/2} applied to each basis vector defines the Gram columns below.
The trace identity is precisely (5.13), independently summed upstream.
Thus the hypotheses have the exact physical content required, rather
than pretending to construct the whole infinite interacting QFT.

For every fixed 0<b<1 and fugacity y∈[0,b], absolute weights of all
winding-pair terms are dominated by b^{2k+2m} times the finite positive
thermal trace at b. In particular the PD₂ double-winding sum in Eq.(6.7)
of hep-th/0408178 has no pole at the free Hagedorn point. This fills the
absolute convergence estimate that footnote 2 there left numerical.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open scoped InnerProductSpace
variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure ThermalInput (α V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  twiceEnergy : α→ℕ
  energy_min : ∀ a,2≤twiceEnergy a
  rootVec : α×α→V
  swap_norm : ∀ a b,‖rootVec (b,a)‖=‖rootVec (a,b)‖
  trace_identity : ∀ y : ℝ,0≤y→y<1→
    HasSum (fun p : α×α=>y^(twiceEnergy p.1+twiceEnergy p.2)*‖rootVec p‖^2)
      (physicalTrace y)

def diagonalWeight (S : ThermalInput α V) (y : ℝ) (p : α×α) :=
  y^(S.twiceEnergy p.1+S.twiceEnergy p.2)*‖S.rootVec p‖^2

def windingWeight (y : ℝ) (k n : ℕ) : ℂ :=
  (((-1:ℂ)^k)*(y:ℂ)^(k+1))^n

/-- k,m index positive windings k+1,m+1; the signs encode fermionic
cyclic statistics, not replacement of the thermal trace by an index. -/
def permutedTerm (S : ThermalInput α V) (y : ℝ) (k m : ℕ) (p : α×α) : ℂ :=
  ((-1:ℂ)^(S.twiceEnergy p.1*S.twiceEnergy p.2))*
    windingWeight y k (S.twiceEnergy p.1)*windingWeight y m (S.twiceEnergy p.2)*
    inner ℂ (S.rootVec (p.2,p.1)) (S.rootVec p)

theorem weight_norm {y : ℝ} (hy : 0≤y) (k n : ℕ) :
    ‖windingWeight y k n‖=y^((k+1)*n) := by
  simp [windingWeight,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hy,pow_mul]

theorem weight_bound {y b : ℝ} (hy : 0≤y) (hb : y≤b) (h1 : b≤1)
    (k n : ℕ) (hN : 2≤n) :
    ‖windingWeight y k n‖≤(b^2)^k*b^n := by
  have hb0 : 0≤b := hy.trans hb
  rw [weight_norm hy]
  calc y^((k+1)*n)≤b^((k+1)*n) := pow_le_pow_left₀ hy hb _
       _=b^(k*n)*b^n := by rw [Nat.add_mul,one_mul,pow_add]
       _≤(b^2)^k*b^n := by
         rw [←pow_mul,mul_comm 2 k]
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb0 _)
         exact pow_le_pow_of_le_one hb0 h1 (Nat.mul_le_mul_left k hN)

theorem offdiag_bound (S : ThermalInput α V) (p : α×α) :
    ‖inner ℂ (S.rootVec (p.2,p.1)) (S.rootVec p)‖≤‖S.rootVec p‖^2 := by
  calc _≤‖S.rootVec (p.2,p.1)‖*‖S.rootVec p‖ := norm_inner_le_norm _ _
       _=_ := by rw [S.swap_norm];ring

theorem absolute_term_bound (S : ThermalInput α V) {y b : ℝ}
    (hy : 0≤y) (hb : y≤b) (h1 : b≤1) (k m : ℕ) (p : α×α) :
    ‖permutedTerm S y k m p‖≤
      ((b^2)^k*(b^2)^m)*diagonalWeight S b p := by
  have b0 := hy.trans hb
  have K := weight_bound hy hb h1 k _ (S.energy_min p.1)
  have M := weight_bound hy hb h1 m _ (S.energy_min p.2)
  have O := offdiag_bound S p
  simp only [permutedTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  change ‖windingWeight y k (S.twiceEnergy p.1)‖*
    ‖windingWeight y m (S.twiceEnergy p.2)‖*‖inner ℂ (S.rootVec (p.2,p.1)) (S.rootVec p)‖≤_
  calc
    _≤(((b^2)^k*b^(S.twiceEnergy p.1))*((b^2)^m*b^(S.twiceEnergy p.2)))*‖S.rootVec p‖^2 :=
      mul_le_mul (mul_le_mul K M (norm_nonneg _) (by positivity)) O (norm_nonneg _) (by positivity)
    _=_ := by unfold diagonalWeight;rw [pow_add];ring

#print axioms weight_bound
#print axioms offdiag_bound
#print axioms absolute_term_bound
end AdS5CFT4.Perturbative.Hagedorn
