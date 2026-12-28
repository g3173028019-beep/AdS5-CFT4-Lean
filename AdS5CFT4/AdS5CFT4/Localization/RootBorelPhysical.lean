import AdS5CFT4.Localization.RootBorelReadout
import AdS5CFT4.Localization.ClassicalRootSpectralStrong
/-! Actual finite classical root-system measurement and its rational
Borel transform. Pair roots use the true even/odd relative-coordinate
density, axis roots the actual parity-odd diagonal, transported to
variance two by real Gaussian scaling. The B/C axis root length changes
the vertical heat cost by 2/k² (k=1 or 2). No all-instanton lift. -/
noncomputable section
open Real Polynomial Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace AdS5CFT4.Localization.RootBorel
open AdS5CFT4.Localization ClassicalRootMass SelectedJoint OrientifoldHermiteParity
open MassLaplacianKernel MassKernel

def pairP(n k:ℕ):ℝ[X]:=gapPoly (occ (n+2) k)
def axisP(n k:ℕ):ℝ[X]:=
  ∑i:Fin (n+2),C (1/((occ (n+2) k i).factorial:ℝ))*
    ((hermiteR (occ (n+2) k i)).comp (C (sqrt 2)⁻¹*X))^2

lemma pair_nonneg'(n k:ℕ)(x:ℝ):0≤(pairP n k).eval x:=gapPoly_nonneg _ _
lemma pair_even'(n k:ℕ)(x:ℝ):(pairP n k).eval (-x)=(pairP n k).eval x:=gapPoly_even _ _
lemma pair_zero(n k:ℕ):(pairP n k).eval 0=0:=by
  unfold pairP
  rw [gapPoly_read]
  simp [SelectedJoint.pair,pow_two]


lemma axis_read'(n k:ℕ)(x:ℝ):(axisP n k).eval x=SelectedJoint.kernel (occ (n+2) k) (x/sqrt 2) (x/sqrt 2):=by
  unfold axisP SelectedJoint.kernel SelectedJoint.term
  rw [eval_finsetSum]
  apply sum_congr rfl;intro i _
  simp only [eval_mul,eval_C,eval_pow,eval_comp,eval_X]
  rw [show (sqrt (2:ℝ))⁻¹*x=x/sqrt 2 by ring]
  ring
lemma axis_nonneg'(n k:ℕ)(x:ℝ):0≤(axisP n k).eval x:=by
  unfold axisP
  rw [eval_finsetSum]
  apply sum_nonneg
  intro i _
  simp only [eval_mul,eval_C,eval_pow]
  positivity
lemma axis_hermite(n k:ℕ)(i:Fin (n+2))(x:ℝ):
    (hermiteR (occ (n+2) k i)).eval x=x^parity k*(parityPoly (parity k) i).eval (x^2):=by
  unfold occ OrientifoldWilson.chosen occupation
  exact hermite_reassembled (parity k) i (parity_le k) x
lemma axis_even'(n k:ℕ)(x:ℝ):(axisP n k).eval (-x)=(axisP n k).eval x:=by
  rw [axis_read',axis_read']
  unfold SelectedJoint.kernel SelectedJoint.term
  apply sum_congr rfl
  intro i _
  rw [show -x/sqrt 2= -(x/sqrt 2) by ring]
  simp only [axis_hermite,neg_sq]
  cases E:parity k with
  |zero=>simp
  |succ j=>
    have F:=parity_le k
    rw [E] at F
    have H:j=0:=by omega
    subst j
    simp
lemma axis_zero(n k:ℕ)(K:k≠0):(axisP n k).eval 0=0:=by
  rw [axis_read']
  unfold SelectedJoint.kernel SelectedJoint.term
  simp [axis_hermite,parity,K]

lemma axis_transport(n k:ℕ)(s:ℝ):
    (∫x:ℝ,axisTest k s x*SelectedJoint.kernel (occ (n+2) k) x x ∂stdGaussian)=
      obs (axisP n k) (s*k/sqrt 2):=by
  have S:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  have M:stdGaussian.map (fun x:ℝ↦sqrt 2*x)=gaussianReal 0 2:=by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact S
  unfold obs
  have Gm:Measurable (fun z:ℝ↦J (s*k/sqrt 2*z)* (axisP n k).eval z):=
    (DGWThreeGap.J_measurable.comp (by fun_prop)).mul (axisP n k).continuous.measurable
  rw [←M,integral_map (by fun_prop) Gm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [axis_read',show sqrt 2*x/sqrt 2=x by field_simp [(sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne'],
      axis_read,show s*(k*x)=(s*k/sqrt 2)*(sqrt 2*x) by field_simp [(sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne']]

def Yaxis(Y:ℝ)(k:ℕ):ℝ:=2*Y/(k:ℝ)^2
lemma Yaxis_pos{Y:ℝ}(H:0<Y){k:ℕ}(K:k≠0):0<Yaxis Y k:=by
  unfold Yaxis
  have E:(k:ℝ)≠0:=by exact_mod_cast K
  positivity
lemma axis_scale{Y:ℝ}(H:0<Y){k:ℕ}(K:k≠0):
    (1/(2*sqrt Y))*k/sqrt 2=1/(2*sqrt (Yaxis Y k)):=by
  have P:0<(k:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero K)
  unfold Yaxis
  rw [sqrt_div (by positivity),sqrt_mul (by norm_num : 0≤(2:ℝ)),sqrt_sq P.le]
  field_simp [(sqrt_pos.mpr H).ne',(sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne',P.ne']

theorem actual_root_vertical(n k:ℕ)(K:k≤2){Y:ℝ}(H:0<Y):
    G (n+2) k (1/(2*sqrt Y))=
      4*(sqrt Y/sqrt π)*∑'j,V (pairP n k) ((p j)^2*Y)+
      (if k=0 then 0 else 4*(sqrt (Yaxis Y k)/sqrt π)*∑'j,V (axisP n k) ((p j)^2*Yaxis Y k)):=by
  rw [G_spectral n k K]
  change 2*obs (pairP n k) (1/(2*sqrt Y))+(if k=0 then 0 else 2*(∫z:ℝ,axisTest k (1/(2*sqrt Y)) z*SelectedJoint.kernel (occ (n+2) k) z z ∂stdGaussian))=_
  rw [vertical _ (pair_nonneg' n k) (pair_even' n k) H]
  by_cases A:k=0
  · simp [A];ring
  · rw [if_neg A,if_neg A,axis_transport,axis_scale H A,
      vertical _ (axis_nonneg' n k) (axis_even' n k) (Yaxis_pos H A)]
    ring
theorem pair_absolute(n k:ℕ){Y:ℝ}(H:0<Y):Summable (fun j↦|V (pairP n k) ((p j)^2*Y)|):=
  vertical_absolute _ (pair_nonneg' n k) (pair_even' n k) H
theorem axis_absolute(n k:ℕ)(K:k≠0){Y:ℝ}(H:0<Y):
    Summable (fun j↦|V (axisP n k) ((p j)^2*Yaxis Y k)|):=
  vertical_absolute _ (axis_nonneg' n k) (axis_even' n k) (Yaxis_pos H K)
theorem pair_zero_cost(n k:ℕ):V (pairP n k) 0=0:=half_zero _ (pair_zero n k)
theorem axis_zero_cost(n k:ℕ)(K:k≠0):V (axisP n k) 0=0:=half_zero _ (axis_zero n k K)
#print axioms actual_root_vertical
#print axioms pair_absolute
#print axioms axis_absolute
#print axioms pair_zero_cost
#print axioms axis_zero_cost
end AdS5CFT4.Localization.RootBorel
