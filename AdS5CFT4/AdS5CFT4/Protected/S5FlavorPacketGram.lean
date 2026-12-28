import AdS5CFT4.Protected.S5FlavorMeasuredGram
import AdS5CFT4.Protected.S5NullPowerSpan
import AdS5CFT4.Protected.SingleParticleQuadraticGround
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A genuine measured finite sum of null-polarized operators. Its
color Gram is proportional to the independently measured round S⁵
Gram with an exact degree-dependent constant. The parameters may be
any finite set of null polarizations, not just mutually orthogonal
highest weights. Finite-rank positivity and trace subtraction are
retained in the monic single-particle specialization. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange RoundFive.GeneralMoment
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous projected_single_nonzero)
open AdS5CFT4.Protected.WickReal.Frame (pairing)
open scoped Classical ComplexConjugate
variable {E:Type*}[Fintype E]

def angularSum(j:ℕ)(c:Null→₀ℂ):P:=∑v∈c.support,C (c v)*lin v.val^j
def colorSum(F:Poly E)(c:Null→₀ℂ):Poly (Axis×E):=∑v∈c.support,C (c v)*weightedLift v.val F

lemma angular_hom(j:ℕ)(c:Null→₀ℂ):(angularSum j c).IsHomogeneous j:=by
 unfold angularSum;apply IsHomogeneous.sum;intro v _;apply IsHomogeneous.C_mul
 simpa using (lin_hom v.val).pow j
lemma angular_harm(j:ℕ)(c:Null→₀ℂ):lap (angularSum j c)=0:=by
 unfold angularSum;rw [map_sum]
 apply sum_eq_zero;intro v _
 rw [show C (c v)*lin v.val^j=c v • lin v.val^j by rw [smul_eq_C_mul],lap.map_smul,linpow_lap _ _ v.property,smul_zero]

lemma angular_pure_pair(j:ℕ)(a b:Six):
 Gaussian.inner (lin a^j) (lin b^j)=(j.factorial:ℂ)*pairing a b^j:=by
 have H:(lin b^j).IsHomogeneous j:=by simpa using (lin_hom b).pow j
 have X:bar (bar a)=a:=by ext i;simp [bar]
 have Z:=reproduce j (bar a) (lin b^j) H
 rw [X] at Z
 rw [Z]
 simp only [map_pow,lin,map_sum,map_mul,eval_C,eval_X]
 unfold pairing bar;simp_rw [mul_comm (b _) (conj (a _))]

lemma exact_packet_Gram(F G:Poly E)(j:ℕ)(HG:G.IsHomogeneous j)(c d:Null→₀ℂ):
 (j.factorial:ℂ)*Gaussian.inner (colorSum F c) (colorSum G d)=
 Gaussian.inner F G*Gaussian.inner (angularSum j c) (angularSum j d):=by
 unfold colorSum angularSum
 simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right,scale_left,scale_right]
 -- The two scalar weights are common to the literal two finite sums.
 simp only [actual_weighted_Gram _ _ _ _ j HG,angular_pure_pair,Finset.mul_sum]
 apply sum_congr rfl;intro a ha
 apply sum_congr rfl;intro b hb
 rw [WickReal.Frame.inner_scalarL,WickReal.Frame.inner_scalarR,actual_weighted_Gram _ _ _ _ j HG];ring

/-- The angular metric is the ordinary geometric volume π³, not a
unit sphere probability convention. -/
theorem actual_angular_measure(F G:Poly E)(j:ℕ)(HG:G.IsHomogeneous j)(c d:Null→₀ℂ):
 ((j.factorial:ℂ)*harmonicScale j)*Gaussian.inner (colorSum F c) (colorSum G d)=
 Gaussian.inner F G*(∫s:S,conj (eval (real6 s) (angularSum j c))*eval (real6 s) (angularSum j d) ∂angular):=by
 rw [measured_harmonic j _ _ (angular_hom _ _) (angular_hom _ _) (angular_harm _ _),mul_comm (j.factorial:ℂ),mul_assoc,exact_packet_Gram _ _ _ HG];ring

lemma angularCombination_read(j:ℕ)(c:Null→₀ℂ):
 (Finsupp.linearCombination ℂ (pure j) c).val=angularSum j c:=by
 unfold angularSum;rw [Finsupp.linearCombination_apply]
 simp [Finsupp.sum,smul_eq_C_mul,pure]

theorem represents_all_harmonics(k:ℕ)(H:S5Spectral.Harmonic k):∃c:Null→₀ℂ,angularSum (k+2) c=H.val.val:=by
 have M:H.val∈LinearMap.range (Finsupp.linearCombination ℂ (pure (k+2))):=by
  rw [Finsupp.range_linearCombination,←powers,actual_null_span];exact H.property
 obtain ⟨c,e⟩:=M
 exact ⟨c,by rw [←angularCombination_read, e]⟩

lemma exact_monic_null_Gram{N j:ℕ}(hN:j≤N)(hj:2≤j)(a b:Null):
 Gaussian.inner (weightedLift a.val (projectedSingle N j)) (weightedLift b.val (projectedSingle N j))=
 (pairing a.val b.val)^j*Gaussian.inner (projectedSingle N j) (projectedSingle N j):=
 actual_weighted_Gram _ _ _ _ j (projected_homogeneous _ _)

lemma actual_monic_norm_pos{N j:ℕ}(hN:j≤N)(hj:2≤j):0<(Gaussian.inner (projectedSingle N j) (projectedSingle N j)).re:=
 Gaussian.self_pos _ (projected_single_nonzero hN (by omega))

#print axioms actual_angular_measure
#print axioms represents_all_harmonics
#print axioms exact_monic_null_Gram
end AdS5CFT4.Protected.S5Packet
