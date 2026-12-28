import AdS5CFT4.Moduli.TenS5ChiralE6GaugeSignConjugate
import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorMass
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
/-- All offdiagonal original gauge scalar-current coefficients vanish
by actual SO3×SO3 sign covariance; not inferred from single-pair
mass coefficients or diagonal T alone. -/
theorem actual_cross_gauge_zero(d:Vec)(χ:ℝ)(g k:Pair15)(h:g≠k):(commM (ordinaryJ g) (lower d χ)*commM (ordinaryJ k) (upper d χ)).trace=0:=by
 obtain ⟨q,Q⟩:=cert_sign_separate g k h
 let A:=commM (ordinaryJ g) (lower d χ)
 let B:=commM (ordinaryJ k) (upper d χ)
 have E:((signGauge q g:ℤ):ℝ)*(signGauge q k:ℝ)= -1:=by exact_mod_cast Q
 have Z:(signGauge q g:ℝ)•A*((signGauge q k:ℝ)•B)= -(A*B):=by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,E,neg_one_smul]
 have H:=actual_Ztrace q (A*B)
 have ZA:Zsign q*A*Zsign q=(signGauge q g:ℝ)•A:=actual_Zcomm q g _ (actual_Zlower q d χ)
 have ZB:Zsign q*B*Zsign q=(signGauge q k:ℝ)•B:=actual_Zcomm q k _ (actual_Zupper q d χ)
 rw [actual_Zprod,ZA,ZB,Z,Matrix.trace_neg] at H
 change (A*B).trace=0;linarith
/-- Literal derivative for arbitrary all fifteen independent gauge
components, linearly assembled from original BHS Eq4.13. -/
lemma actual_allGauge_upper(d:Vec)(χ:ℝ)(a:Pair15→ℝ):(∑g:Pair15,gaugeDiffUpper d χ g (a g))=commM (∑g:Pair15,a g•ordinaryJ g) (upper d χ):=by
 unfold gaugeDiffUpper commM;simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_sub,sum_sub_distrib]
lemma actual_allGauge_lower(d:Vec)(χ:ℝ)(a:Pair15→ℝ):(∑g:Pair15,gaugeDiffLower d χ g (a g))=commM (∑g:Pair15,a g•ordinaryJ g) (lower d χ):=by
 unfold gaugeDiffLower commM;simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_sub,sum_sub_distrib]
def originalAllGaugeK(d:Vec)(χ:ℝ)(a:Pair15→ℝ):ℝ:=(1/24)*((∑g:Pair15,gaugeDiffLower d χ g (a g))*(∑g:Pair15,gaugeDiffUpper d χ g (a g))).trace
/-- Complete fixed-scalar 15-direction mass quadratic form before
true vector/tensor kinetic normalization. Actual mixed 3×3 and
singleton blocks independently verified in GaugeTensorPhysical. -/
theorem actual_allGaugeK(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(a:Pair15→ℝ):originalAllGaugeK d χ a=∑g:Pair15,-rawHiggs d χ g*(a g)^2/2:=by
 have E(g:Pair15):(∑k:Pair15,(gaugeDiffLower d χ g (a g)*gaugeDiffUpper d χ k (a k)).trace)=(gaugeDiffLower d χ g (a g)*gaugeDiffUpper d χ g (a g)).trace:=by
   apply sum_eq_single g
   · intro k _ hk;unfold gaugeDiffLower gaugeDiffUpper
     simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
     rw [actual_cross_gauge_zero d χ g k hk.symm];simp
   · simp
 have R:(∑g:Pair15,gaugeDiffLower d χ g (a g))*(∑k:Pair15,gaugeDiffUpper d χ k (a k))=(∑g:Pair15,∑k:Pair15,gaugeDiffLower d χ g (a g)*gaugeDiffUpper d χ k (a k)):=by
   rw [Matrix.sum_mul]
   apply sum_congr rfl;intro g _;rw [Matrix.mul_sum]
 have T:((∑g:Pair15,gaugeDiffLower d χ g (a g))*(∑k:Pair15,gaugeDiffUpper d χ k (a k))).trace=(∑g:Pair15,(gaugeDiffLower d χ g (a g)*gaugeDiffUpper d χ g (a g)).trace):=by
   rw [R,Matrix.trace_sum]
   apply sum_congr rfl;intro g _;rw [Matrix.trace_sum,E g]
 unfold originalAllGaugeK;rw [T,Finset.mul_sum]
 apply sum_congr rfl;intro g _
 exact actual_original_gaugeK d tp χ g (a g)
/-- The selected round-neutral (not necessarily stationary) chiral
configuration: six unbroken SO3×SO3 gauge directions, nine positive
mixed transverse-vector mass parameters, and six massive tensor
doublets. True shifted inside Maxwell coefficient used. -/
theorem actual_round_block_mass(χ:ℝ)(hn:χ≠0):
 (∀i:Axis,rawHiggs (fun _=>1) χ (complementPair i)/(fG (fun _=>1) χ i-(cGU (fun _=>1) χ i)^2/fU (fun _=>1) χ i)=0∧fU (fun _=>1) χ i*fV (fun _=>1) i=cosh χ)∧
 (∀g:Pair15,mixed g=true→ rawHiggs (fun _=>1) χ g/lower (fun _=>1) χ (.inl g) (.inl g)=2*(cosh χ-1)∧0<2*(cosh χ-1)):=by
 have tp:∀i:Axis,0<(fun _:Axis=>(1:ℝ)) i:=by intro i;norm_num
 constructor
 · intro i;rw [actual_inside_canonical_mass _ tp,actual_tensor_mass_coeff];simp [tD]
 · intro g hg;rw [actual_mixed_canonical_mass _ tp χ g hg];constructor
   · simp [tD];ring
   · have H:=one_lt_cosh.mpr hn;linarith
#print axioms actual_cross_gauge_zero
#print axioms actual_allGauge_upper
#print axioms actual_allGauge_lower
#print axioms actual_allGaugeK
#print axioms actual_round_block_mass
end AdS5CFT4.Moduli.ChiralE6
