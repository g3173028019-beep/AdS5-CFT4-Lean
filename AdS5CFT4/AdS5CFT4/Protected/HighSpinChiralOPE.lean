import AdS5CFT4.Protected.HighSpinChiralOPEJets
import AdS5CFT4.Protected.HighSpinWickDisplacement
import AdS5CFT4.Protected.HighSpinWickNorm
import Mathlib.Data.Nat.Choose.Sum

/-! Genuine selected free complex-adjoint O2,̅O2,J_s three-point.
O2=∑_c Z_c²; independent complex Gaussian field cross covariance
δ_cd κ/Q_ij. The two identical legs of each external chiral
quadratic give 2·2=4 connected bijections. All three vertex color
labels must coincide; no interacting finite-coupling protection
for J_s is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset Complex
open scoped BigOperators Classical
def actualJet(t:ℝ)(ht:t≠0)(x:Point)(κ:ℂ)(k:ℕ):ℂ:=
  evaluate x (jet zPlus k (κ • invQ t ht))
def singleTriangle(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q₁₂:ℂ)(s:ℕ):ℂ:=
  ∑k∈range (s+1),coef s k *
      actualJet t₁ h₁ x₁ κ k * actualJet t₂ h₂ x₂ κ (s-k) * (κ/q₁₂)
lemma oneTriangle_term(s k:ℕ)(hk:k≤s)(a b κ q₁ q₂ q₁₂:ℂ):
    coef s k*(κ*(-2:ℂ)^k*(k.factorial:ℂ)*a^k/q₁)*
    (κ*(-2:ℂ)^(s-k)*((s-k).factorial:ℂ)*b^(s-k)/q₂)*(κ/q₁₂)=
    (κ^3*(-2:ℂ)^s*(s.factorial:ℂ)/(q₁*q₂*q₁₂))*((s.choose k:ℂ)*(-a)^k*b^(s-k)):=by
  have A:(-2:ℂ)^k*(-2:ℂ)^(s-k)=(-2:ℂ)^s:=by rw [←pow_add,Nat.add_sub_of_le hk]
  have B:(s.choose k:ℂ)*(k.factorial:ℂ)*((s-k).factorial:ℂ)=(s.factorial:ℂ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold coef
  rw [show (-a)^k=(-1:ℂ)^k*a^k by rw [←mul_pow];congr 1;ring]
  calc _=(κ^3*((-2:ℂ)^k*(-2:ℂ)^(s-k))*((s.choose k:ℂ)*(k.factorial:ℂ)*((s-k).factorial:ℂ))/(q₁*q₂*q₁₂))*
       ((s.choose k:ℂ)*((-1:ℂ)^k*a^k)*b^(s-k)):=by ring
       _=_:=by rw [A,B]
theorem actual_chiral_triangle(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q₁₂:ℂ)(s:ℕ):
    singleTriangle t₁ t₂ h₁ h₂ x₁ x₂ κ q₁₂ s=
      κ^3*(-2:ℂ)^s*(s.factorial:ℂ)*(sourceFactor t₂ x₂-sourceFactor t₁ x₁)^s/
      (distanceQ t₁ x₁*distanceQ t₂ x₂*q₁₂):=by
  unfold singleTriangle actualJet
  simp_rw [true_chiral_jet]
  rw [sum_congr rfl (fun k hk=>oneTriangle_term s k (Nat.le_of_lt_succ (mem_range.mp hk)) _ _ _ _ _ _),←mul_sum]
  have E:(∑k∈range (s+1),(s.choose k:ℂ)*(-sourceFactor t₁ x₁)^k*(sourceFactor t₂ x₂)^(s-k))=
      (sourceFactor t₂ x₂-sourceFactor t₁ x₁)^s:=by
    rw [sub_eq_neg_add,add_pow]
    apply sum_congr rfl;intro k hk;ring
  rw [E];ring
/-- Literal finite-color Kronecker constraints in one triangle. A
single connected pairing gives precisely d, not d³. -/
def delta(d:ℕ)(a b:Fin d):ℂ:=if a=b then 1 else 0
lemma one_color(d:ℕ)(a:Fin d):∑b:Fin d,delta d a b=1:=by simp [delta,eq_comm]
lemma two_constraints(d:ℕ)(a b:Fin d):∑c:Fin d,delta d b c*delta d c a=delta d b a:=by
  rw [sum_eq_single b]
  · simp [delta]
  · intro c hc H;simp [delta,Ne.symm H]
  · simp
lemma triangle_color(d:ℕ):∑a:Fin d,∑b:Fin d,∑c:Fin d,delta d a b*delta d b c*delta d c a=(d:ℂ):=by
  have E(a b:Fin d):∑c:Fin d,delta d a b*delta d b c*delta d c a=delta d a b:=by
    simp_rw [mul_assoc]
    rw [←mul_sum,two_constraints]
    by_cases H:a=b <;>simp [delta,H,eq_comm]
  simp_rw [E,one_color]
  simp
def fullTriangle(d:ℕ)(s:ℕ)(T:ℂ):ℂ:=
  (∑a:Fin d,∑b:Fin d,∑c:Fin d,delta d a b*delta d b c*delta d c a)*(2:ℂ)^2*I^s*T
theorem literal_free_OPE_coefficient(d s:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ q₁₂:ℂ):
    fullTriangle d s (singleTriangle t₁ t₂ h₁ h₂ x₁ x₂ κ q₁₂ s)=
      4*(d:ℂ)*I^s*κ^3*(-2:ℂ)^s*(s.factorial:ℂ)*(sourceFactor t₂ x₂-sourceFactor t₁ x₁)^s/
       (distanceQ t₁ x₁*distanceQ t₂ x₂*q₁₂):=by
  unfold fullTriangle;rw [triangle_color,actual_chiral_triangle];ring
/-- The third Wick leg has the literal difference displacement
between the two external insertions in the same real transverse
slice. Both separations relative to J_s and their mutual axial
separation are nonzero. No freely fitted three-point denominator. -/
def actualThree(d s:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ:ℂ):ℂ:=
  fullTriangle d s (singleTriangle t₁ t₂ h₁ h₂ x₁ x₂ κ (distanceQ (t₁-t₂) (x₁-x₂)) s)
theorem separated_free_OPE(d s:ℕ)(t₁ t₂:ℝ)(h₁:t₁≠0)(h₂:t₂≠0)(x₁ x₂:Point)(κ:ℂ):
    actualThree d s t₁ t₂ h₁ h₂ x₁ x₂ κ=
      4*(d:ℂ)*I^s*κ^3*(-2:ℂ)^s*(s.factorial:ℂ)*(sourceFactor t₂ x₂-sourceFactor t₁ x₁)^s/
       (distanceQ t₁ x₁*distanceQ t₂ x₂*distanceQ (t₁-t₂) (x₁-x₂)):=literal_free_OPE_coefficient d s t₁ t₂ h₁ h₂ x₁ x₂ κ _
#print axioms actual_chiral_triangle
#print axioms triangle_color
#print axioms literal_free_OPE_coefficient
#print axioms separated_free_OPE
end AdS5CFT4.Protected.HighSpin
