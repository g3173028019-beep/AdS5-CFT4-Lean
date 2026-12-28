import AdS5CFT4.Protected.HeavyLightQuadraticVariance
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset MeasureTheory MvPolynomial Gaussian Matrix
open AdS5CFT4.Protected.BPSProductGradient (state grad actual_norm universal_mean cov)
open AdS5CFT4.Perturbative.HolomorphicFterm (H)
variable {N:ℕ}
def normalizedVariance(F G:P N):ℝ:=
 (Gaussian.inner (H (state F G)) (H (state F G))).re/(Gaussian.inner (state F G) (state F G)).re-
 ((Gaussian.inner (H (state F G)) (state F G)/Gaussian.inner (state F G) (state F G)).re)^2
/-- Actual normalized variance of the original one-loop operator for measured
centered light t₂ data, with historical physical covariance and invariant
heavy differential as explicit premises. -/
theorem true_variance_bound{p:ℕ}(F G:P N)(hN:2≤N)(hp:0<p)(hpN:p≤N)
 (F0:F≠0)(G0:G≠0)(HF:F.IsHomogeneous p)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z))
 (GN:Gaussian.inner G G=2*((N:ℂ)^2-1))
 (COV:cov G ((2:ℂ)*Gaussian.inner G G/((N:ℂ)^2-1))):
 0<8*(p:ℝ)-16*(p:ℝ)^2/(((N:ℝ)^2-1)^2) ∧
 8*(p:ℝ)-16*(p:ℝ)^2/(((N:ℝ)^2-1)^2)≤normalizedVariance F G:=by
 have B:=normalized_H2_lower F G hN F0 HF hf hG hZA GN
 have V:=variance_read hN hp hpN _ B
 have mean:=universal_mean (q:=2) F G HF hf hN F0 G0 (by simpa using COV)
 have R:(Gaussian.inner (H (state F G)) (state F G)/Gaussian.inner (state F G) (state F G)).re=4*(N:ℝ)*(p:ℝ)/((N:ℝ)^2-1):=by
  rw [mean]
  have E:(2*(N:ℂ)*(p:ℂ)*(2:ℂ)/((N:ℂ)^2-1))=((4*(N:ℝ)*(p:ℝ)/((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;ring
  simpa only [Nat.cast_ofNat,Complex.ofReal_re] using congrArg Complex.re E
 unfold normalizedVariance
 rw [R]
 exact V
#print axioms true_variance_bound
end AdS5CFT4.Protected.HeavyLightGram
