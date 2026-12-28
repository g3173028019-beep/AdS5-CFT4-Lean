import AdS5CFT4.Localization.SphereBridgeExponentialBound
import AdS5CFT4.Localization.SphereBridgeTraceExp
/-! # Genuine Gaussian two-latitude Wilson exponential pairing
For all fixed finite colour rank and arbitrary fixed sources, the
entire trace-exponential pair is absolutely summable and integrable
with respect to the *original* Gaussian colour measure. Sum/integral
exchange uses a literal dominating product of real Gaussian
exponential moments. No rank limit or compact YM sectors are invoked.
-/
noncomputable section
open MeasureTheory Finset Complex Filter
open scoped Matrix.Norms.Operator ComplexConjugate
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm DGWGapGaussian
def termMajor{N:ℕ}(M:MatN N)(p:ℕ):ℝ:=(N:ℝ)*(‖M‖^p/(p.factorial:ℝ))
theorem term_major_sum{N:ℕ}(M:MatN N):HasSum (termMajor M) ((N:ℝ)*Real.exp ‖M‖):=by
  unfold termMajor
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ‖M‖).mul_left _
def pairMajor{N:ℕ}(M Y:MatN N)(p:ℕ×ℕ):ℝ:=termMajor M p.1*termMajor Y p.2
theorem pair_major_nonneg{N:ℕ}(M Y:MatN N)(p:ℕ×ℕ):0≤pairMajor M Y p:=by unfold pairMajor termMajor;positivity
theorem pair_major_summable{N:ℕ}(M Y:MatN N):Summable (pairMajor M Y):=by
  rw [summable_prod_of_nonneg (fun p↦pair_major_nonneg M Y p)]
  refine ⟨fun p↦(term_major_sum Y).summable.mul_left (termMajor M p),?_⟩
  have H(p:ℕ):(∑'q:ℕ,pairMajor M Y (p,q))=termMajor M p*((N:ℝ)*Real.exp ‖Y‖):=by
    change (∑'q:ℕ,termMajor M p*termMajor Y q)=_
    rw [tsum_mul_left,(term_major_sum Y).tsum_eq]
  simpa only [H] using (term_major_sum M).summable.mul_right _
theorem pair_major_total{N:ℕ}(M Y:MatN N):
    (∑'p,pairMajor M Y p)=(N:ℝ)^2*Real.exp (‖M‖+‖Y‖):=by
  have H:= (term_major_sum M).mul (term_major_sum Y) (pair_major_summable M Y)
  unfold pairMajor
  rw [H.tsum_eq,Real.exp_add]
  ring
theorem term_pair_major{N:ℕ}[NeZero N](M Y:MatN N)(p:ℕ×ℕ):
    ‖conj (traceTerm p.1 M)*traceTerm p.2 Y‖≤pairMajor M Y p:=by
  rw [norm_mul,Complex.norm_conj]
  unfold pairMajor termMajor
  exact mul_le_mul (trace_term_norm _ _) (trace_term_norm _ _) (norm_nonneg _) (by positivity)
theorem trace_exp_pair_hasSum{N:ℕ}[NeZero N](M Y:MatN N):
    HasSum (fun p:ℕ×ℕ↦conj (traceTerm p.1 M)*traceTerm p.2 Y)
      (conj (matrixWilson M)*matrixWilson Y):=by
  apply (Complex.hasSum_conj'.mpr (trace_term_hasSum M)).mul (trace_term_hasSum Y)
  exact (pair_major_summable M Y).of_norm_bounded (term_pair_major M Y)
@[fun_prop] theorem bridge_matrix_cont{N m:ℕ}(g:ℝ)(d:Fin m→ℝ)(i:ℕ):
    Continuous (matrixBridge (N:=N) g d i):=by
  apply continuous_matrix
  intro j k
  unfold matrixBridge material colourBridge bridge lin
  split_ifs <;> fun_prop
def sourceMatrix{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):MatN N:=(t:ℂ)•matrixBridge g d i z
@[fun_prop] theorem source_matrix_cont{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ):
    Continuous (sourceMatrix (N:=N) g t d i):=by unfold sourceMatrix;fun_prop
def measuredTerm{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(p:ℕ×ℕ)(z:ColourState N m):ℂ:=
    conj (traceTerm p.1 (sourceMatrix g t d i z))*traceTerm p.2 (sourceMatrix g s d k z)
def measuredMajor{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(p:ℕ×ℕ)(z:ColourState N m):ℝ:=
    pairMajor (sourceMatrix g t d i z) (sourceMatrix g s d k z) p
theorem measured_term_cont{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(p:ℕ×ℕ):
    Continuous (measuredTerm (N:=N) g t s d i k p):=by
  unfold measuredTerm traceTerm
  fun_prop
theorem measured_major_total_i{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Integrable (fun z:ColourState N m↦∑'p,measuredMajor g t s d i k p z) (colourMeasure N m):=by
  unfold measuredMajor
  simp_rw [pair_major_total]
  have H:Continuous (fun z:ColourState N m↦(N:ℝ)^2*Real.exp (‖sourceMatrix g t d i z‖+‖sourceMatrix g s d k z‖)):=by fun_prop
  apply Integrable.mono' ((increment_exp_i (N:=N) (amplitude (N:=N) g t d i + amplitude (N:=N) g s d k)).const_mul ((N:ℝ)^2)) H.aestronglyMeasurable
  exact Eventually.of_forall (fun z↦by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (matrix_pair_norm_bound g t s d i k z)) (by positivity))
theorem true_exponential_pair{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    HasSum (fun p:ℕ×ℕ↦∫z:ColourState N m,measuredTerm g t s d i k p z ∂colourMeasure N m)
      (∫z:ColourState N m,conj (matrixWilson (sourceMatrix g t d i z))*matrixWilson (sourceMatrix g s d k z)
        ∂colourMeasure N m):=by
  apply hasSum_integral_of_dominated_convergence (measuredMajor g t s d i k)
  · exact fun p↦(measured_term_cont g t s d i k p).aestronglyMeasurable
  · exact fun p↦Eventually.of_forall (fun z↦term_pair_major (sourceMatrix g t d i z) (sourceMatrix g s d k z) p)
  · exact Eventually.of_forall (fun z↦pair_major_summable (sourceMatrix g t d i z) (sourceMatrix g s d k z))
  · exact measured_major_total_i g t s d i k
  · exact Eventually.of_forall (fun z↦trace_exp_pair_hasSum (sourceMatrix g t d i z) (sourceMatrix g s d k z))
#print axioms pair_major_total
#print axioms true_exponential_pair
end AdS5CFT4.Localization.SphereBridge
