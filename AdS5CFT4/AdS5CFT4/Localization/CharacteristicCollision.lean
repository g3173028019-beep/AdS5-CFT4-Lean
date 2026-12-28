import AdS5CFT4.Localization.CharacteristicDual
/-! Two coincident real characteristic probes in the true localized
finite-rank measure. Continuity is proved via the already measured
compressed one-body matrix, whose entries are affine in the second
probe. This avoids declaring the removable Vandermonde quotient to
be equal to its desired value without controlling the integral. -/
noncomputable section
open Matrix Polynomial Finset MeasureTheory Filter Set
open scoped Matrix Topology
namespace AdS5CFT4.Localization.Characteristic
open WilsonMultiplicative
def source2(x y:ℝ):cartan 2:=![x,y]
def pairAverage(N:ℕ)(x y:ℝ):ℝ:=normalizedChar N (source2 x y)
def pairTest(x y t:ℝ):ℝ:=(x-t)*(y-t)
lemma true_pair(N:ℕ)(x y:ℝ):pairAverage N x y=observable N (pairTest x y):=by
  unfold pairAverage normalizedChar observable
  congr 2
  funext a
  rw [actual_source_product]
  simp [source2,pairTest,Fin.prod_univ_two]
lemma pairAdmissible(N:ℕ)(x y:ℝ):Admissible N (pairTest x y):=by
  intro i j
  have H:=integrable_gaussianPoly (hermiteR i.val*hermiteR j.val*((C x-X)*(C y-X))) 0
  simpa [pairTest,hfun,Polynomial.eval_mul,Polynomial.eval_sub] using H
lemma pair_compressed(N:ℕ)(x y:ℝ):pairAverage N x y=(compressed N (pairTest x y)).det:=by
  rw [true_pair,observable_det (pairAdmissible N x y)]
def pMoment(N:ℕ)(x:ℝ)(i j:Fin N):ℝ:=∫t,hfun i t*hfun j t*(x-t) ∂stdGaussian
def qMoment(N:ℕ)(x:ℝ)(i j:Fin N):ℝ:=∫t,(hfun i t*hfun j t*(x-t))*t ∂stdGaussian
lemma pMoment_L1(N:ℕ)(x:ℝ)(i j:Fin N):Integrable (fun t↦hfun i t*hfun j t*(x-t)) stdGaussian:=by
  have H:=integrable_gaussianPoly (hermiteR i.val*hermiteR j.val*(C x-X)) 0
  simpa [hfun,Polynomial.eval_mul,Polynomial.eval_sub] using H
lemma qMoment_L1(N:ℕ)(x:ℝ)(i j:Fin N):Integrable (fun t↦hfun i t*hfun j t*(x-t)*t) stdGaussian:=by
  have H:=integrable_gaussianPoly (hermiteR i.val*hermiteR j.val*(C x-X)*X) 0
  simpa [hfun,Polynomial.eval_mul,Polynomial.eval_sub] using H
lemma affine_gram(N:ℕ)(x y:ℝ)(i j:Fin N):
    compressed N (pairTest x y) i j=(y*pMoment N x i j-qMoment N x i j)/(i.val.factorial:ℝ):=by
  unfold compressed WilsonMultiplicative.gram pairTest pMoment qMoment
  simp_rw [show ∀t:ℝ,hfun i t*hfun j t*((x-t)*(y-t))=
      y*(hfun i t*hfun j t*(x-t))-hfun i t*hfun j t*(x-t)*t from fun t↦by ring]
  rw [integral_sub ((pMoment_L1 N x i j).const_mul y) (qMoment_L1 N x i j),integral_const_mul]
theorem pair_continuous(N:ℕ)(x:ℝ):Continuous (pairAverage N x):=by
  rw [show pairAverage N x=(fun y↦(compressed N (pairTest x y)).det) from funext (pair_compressed N x)]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp_rw [affine_gram]
  fun_prop
def pairNumerator(N:ℕ)(x y:ℝ):ℝ:=hfun N x*hfun (N+1) y-hfun (N+1) x*hfun N y
lemma base_determinant(x y:ℝ):(Matrix.vandermonde (source2 x y)).det=y-x:=by
  rw [Matrix.det_fin_two]
  simp [Matrix.vandermonde,source2]
lemma shifted_determinant(N:ℕ)(x y:ℝ):(shiftedHermite N (source2 x y)).det=pairNumerator N x y:=by
  rw [Matrix.det_fin_two]
  simp [shiftedHermite,source2,pairNumerator]
lemma pair_homogeneous(N:ℕ)(x y:ℝ):(y-x)*pairAverage N x y=pairNumerator N x y:=by
  have H:=measured_homogeneous N (source2 x y)
  rw [base_determinant,shifted_determinant] at H
  exact H
lemma numerator_jet(N:ℕ)(x:ℝ):
    HasDerivAt (pairNumerator N x)
      (hfun N x*(hermiteR (N+1)).derivative.eval x-hfun (N+1) x*(hermiteR N).derivative.eval x) x:=by
  have A:HasDerivAt (hfun (N+1)) ((hermiteR (N+1)).derivative.eval x) x:=(hermiteR (N+1)).hasDerivAt x
  have B:HasDerivAt (hfun N) ((hermiteR N).derivative.eval x) x:=(hermiteR N).hasDerivAt x
  exact (A.const_mul (hfun N x)).fun_sub (B.const_mul (hfun (N+1) x))
theorem measured_collision(N:ℕ)(x:ℝ):pairAverage N x x=
    hfun N x*(hermiteR (N+1)).derivative.eval x-hfun (N+1) x*(hermiteR N).derivative.eval x:=by
  have C:(pairNumerator N x) x=0:=by unfold pairNumerator;ring
  have S: ∀y:ℝ,y≠x → slope (pairNumerator N x) x y=pairAverage N x y:=by
    intro y Y
    rw [slope_def_field,C,sub_zero,←pair_homogeneous]
    field_simp [sub_ne_zero.mpr Y]
  have J: Tendsto (pairAverage N x) (𝓝[≠] x) (𝓝 (pairAverage N x x)):=
    (pair_continuous N x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D: Tendsto (pairAverage N x) (𝓝[≠] x)
      (𝓝 (hfun N x*(hermiteR (N+1)).derivative.eval x-hfun (N+1) x*(hermiteR N).derivative.eval x)):=by
    apply (numerator_jet N x).tendsto_slope.congr'
    filter_upwards [self_mem_nhdsWithin] with y Y
    exact S y Y
  exact tendsto_nhds_unique J D
#print axioms measured_collision
end AdS5CFT4.Localization.Characteristic
