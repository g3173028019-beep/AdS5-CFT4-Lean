import AdS5CFT4.Localization.SphereBridgeExpPairSeries
/-! # Exact finite-rank entire Wilson-pair expansion in the real Hermite dictionary
For every finite-degree term of the original trace exponential
the inverse Wick transform is a finite polynomial constructed by
the earlier concrete recurrence. The entire double series of those
exact weighted finite Hermite pairings actually converges to the
original measured Wilson pair. No uniform limit in rank is inferred.
-/
noncomputable section
open MeasureTheory MvPolynomial Finset Complex
open scoped ComplexConjugate Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected WickReal.Herm DGWGapGaussian
def rawToWick{ι:Type*}[Fintype ι][DecidableEq ι](p:MvPolynomial ι ℂ):MvPolynomial ι ℂ:=
    Classical.choose (raw_expansion p)
theorem rawToWick_read{ι:Type*}[Fintype ι][DecidableEq ι](p:MvPolynomial ι ℂ)(u:ι→ℝ):
    WickReal.wick (rawToWick p) u=eval (fun e↦(u e:ℂ)) p:=
  Classical.choose_spec (raw_expansion p) u
def traceWick{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i p:ℕ):MvPolynomial (Edge N) ℂ:=
    rawToWick (physicalPoly (rawTraceTerm N t p) g d i)
theorem trace_wick_read{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i p:ℕ)
    (A:0<dot (coeff d i) (coeff d i))(z:ColourState N m):
    traceTerm p (sourceMatrix g t d i z)=
      WickReal.wick (traceWick g t d i p) (fun e↦lin (normalize (coeff d i)) (z e)):=by
  rw [sourceMatrix,←true_poly_term,physical_poly_read _ g d i A,traceWick,rawToWick_read]
def pairWickCoeff{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(p:ℕ×ℕ):ℂ:=
    ∑h∈(traceWick (N:=N) g t d i p.1).support,
      conj ((traceWick (N:=N) g t d i p.1).coeff h)*
      ((traceWick (N:=N) g s d k p.2).coeff h)*
      ((Real.sqrt (area d i*(totalArea d-area d k)/(area d k*(totalArea d-area d i))):ℝ):ℂ)^(degree h)*
      (Gaussian.multiplicity h:ℂ)
theorem term_dictionary{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k)
    (L:0<area d i)(M:area d i<area d k)(R:area d k<totalArea d)(p:ℕ×ℕ):
    (∫z:ColourState N m,measuredTerm g t s d i k p z ∂colourMeasure N m)=pairWickCoeff (N:=N) g t s d i k p:=by
  have V:=interior_dot_pos d D A i L (M.trans R)
  have W:=interior_dot_pos d D A k (L.trans M) R
  have E:0<dot (coeff d i) (coeff d i)*dot (coeff d k) (coeff d k)-(dot (coeff d i) (coeff d k))^2:=by
    rw [pair_determinant d D A i k I]
    exact div_pos (mul_pos (mul_pos L (sub_pos.mpr M)) (sub_pos.mpr R)) A
  unfold measuredTerm
  simp_rw [trace_wick_read _ _ _ _ _ V,trace_wick_read _ _ _ _ _ W]
  have H:=measured_bridge_gram (coeff d i) (coeff d k) V W
    (sub_pos.mpr (corr_square_lt _ _ V W E)) (traceWick (N:=N) g t d i p.1) (traceWick (N:=N) g s d k p.2)
  rw [area_corr d D A i k I L M R] at H
  simpa only [pairWickCoeff,colourMeasure,incrementMeasure,mul_assoc] using H
theorem entire_matrix_wick_dictionary{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(D:∀j,0≤d j)
    (A:0<totalArea d)(i k:ℕ)(I:i≤k)(L:0<area d i)(M:area d i<area d k)(R:area d k<totalArea d):
    HasSum (pairWickCoeff (N:=N) g t s d i k)
      (∫z:ColourState N m,conj (matrixWilson (sourceMatrix g t d i z))*matrixWilson (sourceMatrix g s d k z) ∂colourMeasure N m):=by
  have H:=true_exponential_pair (N:=N) g t s d i k
  simpa only [term_dictionary g t s d D A i k I L M R] using H
#print axioms term_dictionary
#print axioms entire_matrix_wick_dictionary
end AdS5CFT4.Localization.SphereBridge
