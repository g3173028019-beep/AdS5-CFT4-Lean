import AdS5CFT4.Localization.RootBorelPolynomial
/-! Universal true positive-axis Borel readout and zero reciprocal
half-moment for even collision-vanishing Gaussian polynomials.
Summability of the original Matsubara modes is measured directly,
not inferred from a proposed group-dependent modular lift. -/
noncomputable section
open Real Finset Polynomial MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace AdS5CFT4.Localization.RootBorel
open GapBorel DGWThreeIBP MassKernel MassLaplacianKernel

lemma polynomial_L1(P:ℝ[X])(a:ℕ):
    Integrable (fun z:ℝ↦z^a*P.eval z) (gaussianReal 0 2):=by
  have E(z:ℝ):z^a*P.eval z=∑k∈range (P.natDegree+1),P.coeff k*z^(a+k):=by
    conv_lhs=>rw [Polynomial.eval_eq_sum_range]
    rw [mul_sum]
    apply sum_congr rfl;intro k _
    rw [pow_add];ring
  simp_rw [E]
  exact integrable_finsetSum _ (fun k _↦(DGWThreeGap.power_integrable 2 (a+k)).const_mul _)
lemma mode_bound(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(j:ℕ)(s z:ℝ):
    |term j (s*z)*P.eval z|≤(3*s^2*z^2*P.eval z)*(1/(p j)^3):=by
  rw [abs_mul,abs_of_nonneg (Q z)]
  calc
    _≤(3*(s*z)^2/(p j)^3)*P.eval z:=mul_le_mul_of_nonneg_right (DGWThreeGap.term_abs _ _) (Q z)
    _=_:=by ring
lemma mode_L1(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(j:ℕ)(s:ℝ):
    Integrable (fun z:ℝ↦term j (s*z)*P.eval z) (gaussianReal 0 2):=by
  have I:Integrable (fun z:ℝ↦3*s^2*z^2*P.eval z) (gaussianReal 0 2):=by
    exact ((polynomial_L1 P 2).const_mul (3*s^2)).congr (Filter.Eventually.of_forall (fun z↦by ring))
  have M:Measurable (term j):=by unfold term;fun_prop
  apply (I.mul_const (1/(p j)^3)).mono'
    (((M.comp (measurable_const.mul measurable_id)).mul P.continuous.measurable).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun z↦by rw [Real.norm_eq_abs];exact mode_bound P Q j s z)
lemma mode_abs(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(s:ℝ):
    Summable (fun j↦∫z:ℝ,‖term j (s*z)*P.eval z‖ ∂gaussianReal 0 2):=by
  let d:=fun z:ℝ↦3*s^2*z^2*P.eval z
  have I:Integrable d (gaussianReal 0 2):=by
    exact ((polynomial_L1 P 2).const_mul (3*s^2)).congr (Filter.Eventually.of_forall (fun z↦by unfold d;ring))
  apply ((sum_moment (by decide:1<3)).mul_left (∫z,d z ∂gaussianReal 0 2)).of_nonneg_of_le
    (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro j
  rw [←integral_mul_const]
  apply integral_mono (mode_L1 P Q j s).norm (I.mul_const _)
  intro z
  change ‖term j (s*z)*P.eval z‖≤d z*(1/(p j)^3)
  rw [Real.norm_eq_abs];exact mode_bound P Q j s z
def obs(P:ℝ[X])(s:ℝ):ℝ:=∫z:ℝ,J (s*z)*P.eval z ∂gaussianReal 0 2
theorem modes(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(s:ℝ):HasSum (fun j↦mode P j s) (obs P s):=by
  have H:=hasSum_integral_of_summable_integral_norm (mode_L1 P Q · s) (mode_abs P Q s)
  have E(z:ℝ):(∑'j:ℕ,term j (s*z)*P.eval z)=J (s*z)*P.eval z:=((as_sum (s*z)).mul_right (P.eval z)).tsum_eq
  change HasSum (mode P · s) (∫z:ℝ,∑' j,term j (s*z)*P.eval z ∂gaussianReal 0 2) at H
  simp_rw [E] at H
  exact H

def V(P:ℝ[X])(Z:ℝ):ℝ:=∫t in Ioi (0:ℝ),B P t/sqrt t*exp (-Z*t)
theorem positive_axis(P:ℝ[X])(Z:ℝ):V P Z=∫r:ℝ,e Z r*B P (r^2):=by
  unfold V
  rw [show (fun t:ℝ↦B P t/sqrt t*exp (-Z*t))=(fun t:ℝ↦(B P t*exp (-Z*t))/sqrt t) by funext t;ring,
    DGWRankBorelDictionary.square_chart]
  have A:=integral_comp_abs (f:=fun r:ℝ↦e Z r*B P (r^2))
  have E:(fun r:ℝ↦e Z |r| *B P (|r|^2))=(fun r:ℝ↦e Z r*B P (r^2)):=by funext r;unfold e;rw [sq_abs]
  change (∫r:ℝ,e Z |r| *B P (|r|^2))=_ at A
  rw [E] at A
  rw [A,←integral_const_mul]
  congr 1;funext r;unfold e;ring
theorem vertical(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(E:∀z:ℝ,P.eval (-z)=P.eval z){Y:ℝ}(H:0<Y):
    obs P (1/(2*sqrt Y))=2*(sqrt Y/sqrt π)*∑'j,V P ((p j)^2*Y):=by
  rw [←(modes P Q _).tsum_eq]
  simp_rw [mode_exact P E _ H,←positive_axis,tsum_mul_left]
theorem vertical_absolute(P:ℝ[X])(Q:∀z:ℝ,0≤P.eval z)(E:∀z:ℝ,P.eval (-z)=P.eval z){Y:ℝ}(H:0<Y):
    Summable (fun j↦|V P ((p j)^2*Y)|):=by
  have C:0<2*(sqrt Y/sqrt π):=by positivity
  have A:Summable (fun j↦|mode P j (1/(2*sqrt Y))|):=by simpa only [Real.norm_eq_abs] using (modes P Q _).summable.norm
  have R(j:ℕ):|mode P j (1/(2*sqrt Y))|=2*(sqrt Y/sqrt π)* |V P ((p j)^2*Y)|:=by
    rw [mode_exact P E j H,←positive_axis,abs_mul,abs_of_pos C]
  simp_rw [R] at A
  have L:=A.mul_left (2*(sqrt Y/sqrt π))⁻¹
  simpa only [←mul_assoc,inv_mul_cancel₀ C.ne',one_mul] using L

theorem half_zero(P:ℝ[X])(Z:P.eval 0=0):
    V P 0=0:=by
  rw [positive_axis]
  simp only [DGWThreeIBP.e,neg_zero,zero_mul,exp_zero,one_mul]
  unfold B
  rw [integral_const_mul,integral_finsetSum _ (fun h _↦(D_no_gauss_int h).const_mul _)]
  simp_rw [integral_const_mul]
  have E:(∑h∈ix P,coeff P h*(∫r:ℝ,D h (r^2)))=0:=by
    apply sum_eq_zero;intro h _
    by_cases H:h=0
    · subst h;simp [coeff,Polynomial.coeff_zero_eq_eval_zero,Z]
    · rw [D_positive_zero h (by omega),mul_zero]
  rw [E,mul_zero]
#print axioms vertical
#print axioms vertical_absolute
#print axioms half_zero
end AdS5CFT4.Localization.RootBorel
