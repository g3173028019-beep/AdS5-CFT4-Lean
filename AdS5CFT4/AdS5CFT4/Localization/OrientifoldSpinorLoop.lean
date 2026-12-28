import AdS5CFT4.Localization.OrientifoldAndreief
/-! # Actual finite-rank spinor Wilson loops
For a spin global form admitting the spinor line (or the supplied
line/operator with appropriate global data), use the Weyl spinor
character in Giombi--Offertaler 2006.10852 Eq.2.32--2.35 as input.
The normalized half-spin characters are prod cosh ± prod sinh;
the odd-dimensional spinor is prod cosh. The measured D/B parity
Gaussians reduce them exactly to normalized compressed Hermite
determinants. Spinor representations are not representations of the
literal SO vector-group quotient, so local Lie algebra data alone
do not determine line admissibility. No claim about USp spinors.
-/
noncomputable section
open Real Polynomial Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AdS5CFT4.Localization.OrientifoldSpinorLoop
open OrientifoldAndreief SelectedHermiteIntegral OrientifoldWilson OrientifoldHermiteParity

theorem admissible_cosh{n:ℕ}(ν:Fin n→ℕ)(t:ℝ):Admissible ν (fun z↦cosh (t*z)):=by
  intro i j
  have H:Integrable (fun z↦hfun (ν i) z*hfun (ν j) z*exp (t*z)) stdGaussian:=
    admissible_exp ν t i j
  have K:Integrable (fun z↦hfun (ν i) z*hfun (ν j) z*exp ((-t)*z)) stdGaussian:=
    admissible_exp ν (-t) i j
  exact ((H.add K).div_const 2).congr (Filter.Eventually.of_forall (fun z↦by
    dsimp only [Pi.add_apply]
    rw [cosh_eq,←neg_mul]
    ring))
theorem admissible_sinh{n:ℕ}(ν:Fin n→ℕ)(t:ℝ):Admissible ν (fun z↦sinh (t*z)):=by
  intro i j
  have H:Integrable (fun z↦hfun (ν i) z*hfun (ν j) z*exp (t*z)) stdGaussian:=
    admissible_exp ν t i j
  have K:Integrable (fun z↦hfun (ν i) z*hfun (ν j) z*exp ((-t)*z)) stdGaussian:=
    admissible_exp ν (-t) i j
  exact ((H.sub K).div_const 2).congr (Filter.Eventually.of_forall (fun z↦by
    dsimp only [Pi.sub_apply]
    rw [sinh_eq,←neg_mul]
    ring))

theorem tilted_parity(e n m:ℕ)(E:e≤1)(t:ℝ):
    hermiteGram (2*n+e) (2*m+e) (-t)=hermiteGram (2*n+e) (2*m+e) t:=by
  let f:ℝ→ℝ:=fun z↦(hermiteR (2*n+e)).eval z*(hermiteR (2*m+e)).eval z*exp (t*z)
  have M:Measure.map (fun z:ℝ↦ -z) stdGaussian=stdGaussian:=by
    rw [gaussianReal_map_neg,neg_zero]
  have H:=integral_map (μ:=stdGaussian) (φ:=fun z:ℝ↦ -z)
    (show AEMeasurable (fun z:ℝ↦ -z) stdGaussian by fun_prop)
    (f:=f) (show AEStronglyMeasurable f (Measure.map (fun z:ℝ↦ -z) stdGaussian) by unfold f;fun_prop)
  rw [M] at H
  unfold hermiteGram gaussianPoly
  simp only [eval_mul]
  change (∫z,f z ∂stdGaussian)=(∫z,f (-z) ∂stdGaussian) at H
  rw [H]
  apply integral_congr_ae
  filter_upwards [] with z
  unfold f
  simp_rw [hermite_reassembled e _ E,neg_mul, mul_neg,neg_sq]
  cases e with
  | zero=>simp
  | succ e=>
    have Z:e=0:=by omega
    subst e
    simp

theorem actual_cosh_gram(e n:ℕ)(E:e≤1)(t:ℝ)(i j:Fin n):
    gram (chosen e n) (fun z↦cosh (t*z)) i j=
      hermiteGram (chosen e n i) (chosen e n j) t:=by
  unfold gram
  simp_rw [cosh_eq,←neg_mul,←mul_div_assoc,mul_add]
  rw [integral_div,integral_add (admissible_exp _ t i j) (admissible_exp _ (-t) i j)]
  change (gram (chosen e n) (fun z↦exp (t*z)) i j+
    gram (chosen e n) (fun z↦exp ((-t)*z)) i j)/2=_
  rw [gram_exp,gram_exp]
  unfold chosen occupation
  rw [tilted_parity e i j E]
  ring
theorem actual_sinh_gram(e n:ℕ)(E:e≤1)(t:ℝ)(i j:Fin n):
    gram (chosen e n) (fun z↦sinh (t*z)) i j=0:=by
  unfold gram
  simp_rw [sinh_eq,←neg_mul,←mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub (admissible_exp _ t i j) (admissible_exp _ (-t) i j)]
  change (gram (chosen e n) (fun z↦exp (t*z)) i j-
    gram (chosen e n) (fun z↦exp ((-t)*z)) i j)/2=0
  rw [gram_exp,gram_exp]
  unfold chosen occupation
  rw [tilted_parity e i j E]
  ring

def parityExpectation(e n:ℕ)(f:ℝ→ℝ):ℝ:=
  (∫x:cartan n,parityWeyl e x*∏i,f (x i) ∂gaussianCartan n)/
    weightedPartition (parityWeyl e :cartan n→ℝ)
theorem parity_integral(e n:ℕ)(E:e≤1)(f:ℝ→ℝ):
    parityExpectation e n f=observable (chosen e n) f:=by
  unfold parityExpectation observable
  have H:weight (chosen e n)=parityWeyl e:=funext (measure_weight e E)
  rw [←H,weight_partition]
def spinMatrix(e n:ℕ)(t:ℝ):Matrix (Fin n) (Fin n) ℝ:=fun i j↦
  hermiteGram (chosen e n i) (chosen e n j) (t/2)/((chosen e n i).factorial:ℝ)
def spinEven(n:ℕ)(t:ℝ)(chirality:ℝ):ℝ:=
  (∫x:cartan n,rootD x^2*
    ((∏i,cosh (t*x i/2))+chirality*(∏i,sinh (t*x i/2))) ∂gaussianCartan n)/
    weightedPartition (fun x:cartan n↦rootD x^2)
def spinOdd(n:ℕ)(t:ℝ):ℝ:=
  (∫x:cartan n,rootB x^2*(∏i,cosh (t*x i/2)) ∂gaussianCartan n)/
    weightedPartition (fun x:cartan n↦rootB x^2)

theorem parity_cosh_det(e n:ℕ)(E:e≤1)(t:ℝ):
    parityExpectation e n (fun z↦cosh (t/2*z))=(spinMatrix e n t).det:=by
  rw [parity_integral e n E,observable_det _ (chosen_injective e n) (admissible_cosh _ (t/2))]
  have Z:compressed (chosen e n) (fun z↦cosh (t/2*z))=spinMatrix e n t:=by
    ext i j
    unfold compressed spinMatrix
    rw [actual_cosh_gram e n E]
  rw [Z]
theorem parity_sinh_zero(e n:ℕ)(E:e≤1)(N:0<n)(t:ℝ):
    parityExpectation e n (fun z↦sinh (t/2*z))=0:=by
  rw [parity_integral e n E,observable_det _ (chosen_injective e n) (admissible_sinh _ (t/2))]
  have H:compressed (chosen e n) (fun z↦sinh (t/2*z))=0:=by
    ext i j
    unfold compressed
    rw [actual_sinh_gram e n E]
    simp
  letI : Nonempty (Fin n) := ⟨⟨0,N⟩⟩
  rw [H,Matrix.det_zero]

theorem actual_spinEven{n:ℕ}(N:0<n)(t χ:ℝ):spinEven n t χ=(spinMatrix 0 n t).det:=by
  unfold spinEven
  simp_rw [rootD_sq,show ∀x:ℝ,t*x/2=t/2*x by intro x;ring,mul_add,mul_left_comm (parityWeyl 0 _) χ]
  have H:weight (chosen 0 n)=parityWeyl 0:=funext (measure_weight 0 (by norm_num))
  have C:=actual_mul_integrable (chosen 0 n) (admissible_cosh _ (t/2))
  have S:=actual_mul_integrable (chosen 0 n) (admissible_sinh _ (t/2))
  rw [H] at C S
  rw [integral_add C (S.const_mul χ),integral_const_mul,add_div,mul_div_assoc]
  change parityExpectation 0 n (fun z↦cosh (t/2*z))+χ*parityExpectation 0 n (fun z↦sinh (t/2*z))=_
  rw [parity_cosh_det _ _ (by norm_num),parity_sinh_zero _ _ (by norm_num) N,mul_zero,add_zero]
theorem actual_spinOdd(n:ℕ)(t:ℝ):spinOdd n t=(spinMatrix 1 n t).det:=by
  unfold spinOdd
  simp_rw [rootB_sq,show ∀x:ℝ,t*x/2=t/2*x by intro x;ring]
  exact parity_cosh_det 1 n (by norm_num) t
#print axioms tilted_parity
#print axioms actual_spinEven
#print axioms actual_spinOdd
end AdS5CFT4.Localization.OrientifoldSpinorLoop
