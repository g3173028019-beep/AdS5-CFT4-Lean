import AdS5CFT4.Protected.GiantLightPairExact
/-! Genuine independent product Gaussian blocks, including the
absolute integrability and all joint sum-integral exchanges of a
finite packet of separated matrix polynomials. This is the
probability law used to realize controlled cross covariances. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open Finset MvPolynomial Exterior MeasureTheory
open scoped Classical ComplexConjugate

variable {N:ℕ}
abbrev PairChart(N:ℕ):=(Edge N→ℂ)×(Edge N→ℂ)
def pairLaw(N:ℕ):Measure (PairChart N):=
 (Gaussian.ensemble (Edge N)).prod (Gaussian.ensemble (Edge N))

def wavePair(p q:Polys N)(x:PairChart N):ℂ:=eval x.1 p*eval x.2 q

lemma pair_factor(p q r s:Polys N)(x:PairChart N):
 conj (wavePair p q x)*wavePair r s x=
 (conj (eval x.1 p)*eval x.1 r)*(conj (eval x.2 q)*eval x.2 s):=by
 simp only [wavePair,map_mul];ring

set_option maxHeartbeats 1200000 in
lemma wave_pair_L1(p q r s:Polys N):
 Integrable (fun x=>conj (wavePair p q x)*wavePair r s x) (pairLaw N):=by
 simp_rw [pair_factor]
 unfold pairLaw
 exact (Gaussian.integrable_pair p r).mul_prod (Gaussian.integrable_pair q s)

set_option maxHeartbeats 1200000 in
theorem measured_wave_pair(p q r s:Polys N):
 (∫x,conj (wavePair p q x)*wavePair r s x ∂pairLaw N)=Gaussian.inner p r*Gaussian.inner q s:=by
 simp_rw [pair_factor]
 unfold pairLaw Gaussian.inner
 exact integral_prod_mul (μ:=Gaussian.ensemble (Edge N)) (ν:=Gaussian.ensemble (Edge N))
    (fun z:Edge N→ℂ=>conj (eval z p)*eval z r) (fun z:Edge N→ℂ=>conj (eval z q)*eval z s)

variable {ι:Type*}[Fintype ι]
def packet(P Q:ι→Polys N)(x:PairChart N):ℂ:=∑i:ι,wavePair (P i) (Q i) x

lemma packet_density(P Q:ι→Polys N)(x:PairChart N):
 conj (packet P Q x)*packet P Q x=
 ∑i:ι,∑j:ι,conj (wavePair (P i) (Q i) x)*wavePair (P j) (Q j) x:=by
 simp only [packet,map_sum,sum_mul,mul_sum]
 exact sum_comm

theorem packet_L1(P Q:ι→Polys N):
 Integrable (fun x=>conj (packet P Q x)*packet P Q x) (pairLaw N):=by
 simp_rw [packet_density]
 exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>wave_pair_L1 _ _ _ _))

theorem true_packet_measure(P Q:ι→Polys N):
 (∫x,conj (packet P Q x)*packet P Q x ∂pairLaw N)=
 ∑i:ι,∑j:ι,Gaussian.inner (P i) (P j)*Gaussian.inner (Q i) (Q j):=by
 simp_rw [packet_density]
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>wave_pair_L1 _ _ _ _))]
 simp_rw [integral_finsetSum _ (fun j _=>wave_pair_L1 _ _ _ _),measured_wave_pair]

#print axioms true_packet_measure
#print axioms packet_L1
end AdS5CFT4.Protected.GiantHHL.LightPair
