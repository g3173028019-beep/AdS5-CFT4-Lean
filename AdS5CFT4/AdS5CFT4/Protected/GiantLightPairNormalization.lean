import AdS5CFT4.Protected.GiantLightPairCrossMeasure
/-! Unit-variance cross contractions and fully normalized maximal
sphere-giant/light pair in the original U(N) Gaussian. The actual
two-block measure witnesses cross parameter t, not a guessed
position-cross-ratio continuation. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open MvPolynomial Exterior MeasureTheory Finset
open AdS5CFT4.Protected.GiantHHL.Color (fNorm)
open scoped Classical ComplexConjugate
variable {N:ℕ}

theorem true_cross_covariance(t s:ℝ)(e f:Edge N):
 (∫x:PairChart N,conj (x.1 e)*((t:ℂ)*x.1 f+(s:ℂ)*x.2 f) ∂pairLaw N)=
 (t:ℂ)*(if e=f then 1 else 0):=by
 have H(x:PairChart N):conj (x.1 e)*((t:ℂ)*x.1 f+(s:ℂ)*x.2 f)=
    (t:ℂ)*(conj (wavePair (X e) 1 x)*wavePair (X f) 1 x)+
    (s:ℂ)*(conj (wavePair (X e) 1 x)*wavePair 1 (X f) x):=by
   simp [wavePair];ring
 simp_rw [H]
 rw [integral_add ((wave_pair_L1 (X e) 1 (X f) 1).const_mul _)
    ((wave_pair_L1 (X e) 1 1 (X f)).const_mul _)]
 simp_rw [integral_const_mul,measured_wave_pair,coordinate_inner,one_norm,mul_one]
 rw [pair_degree_orthogonal (X e) 1 (isHomogeneous_X ℂ _) (isHomogeneous_one _ _) (by decide)]
 ring

theorem maximal_unit_crossed{N:ℕ}(hN:2≤N)(t s:ℝ)(hu:t^2+s^2=1):
 (∫x,conj (actualCorrelated (column N N) t s x)*actualCorrelated (column N N) t s x ∂pairLaw N)/
  (fNorm N N*(2*(N:ℂ)^2))=(1+(t:ℂ)^2/(N:ℂ))^2:=by
 rw [all_column_crossed (le_refl N) t s hu,if_pos hN,Nat.sub_self]
 norm_num
 have hn:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have hf:fNorm N N≠0:=heavy_norm_nonzero (le_refl N)
 field_simp [hn,hf]
 ring

theorem maximal_connected_cross{N:ℕ}(hN:2≤N)(t s:ℝ)(hu:t^2+s^2=1):
 (∫x,conj (actualCorrelated (column N N) t s x)*actualCorrelated (column N N) t s x ∂pairLaw N)/
  (fNorm N N*(2*(N:ℂ)^2))-1=2*(t:ℂ)^2/(N:ℂ)+(t:ℂ)^4/(N:ℂ)^2:=by
 rw [maximal_unit_crossed hN t s hu]
 have hn:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 field_simp [hn]
 ring

#print axioms true_cross_covariance
#print axioms maximal_unit_crossed
#print axioms maximal_connected_cross
end AdS5CFT4.Protected.GiantHHL.LightPair
