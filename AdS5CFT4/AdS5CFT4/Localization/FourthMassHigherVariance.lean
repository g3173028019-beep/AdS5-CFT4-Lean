import AdS5CFT4.Localization.FourthMassHigherColors
import AdS5CFT4.SUSY.FourthMassSphere
/-! # Genuine connected Gaussian variance through the cubic coupling term
The original Barnes mass insertion I has global bounds
A X−B Y ≤ I ≤ A X and I ≤ A X−B Y+C Z. Squaring uses
I²−(AX)²+2AX BY = (AX−I)²+2AX(BY−AX+I), so the error is genuinely
order s⁸ over the entire eigenvalue domain. Separately square the
measured mean before subtracting; this retains the true connected
colour covariance rather than factorizing independent gaps. -/
open Real MeasureTheory Finset Filter
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassKernel MassPairs MassAction MassHessian MassEnvelope ChiralQuadratic
open AdS5CFT4.SUSY.SphereFourth

def coefA(s:ℝ):ℝ:=6*s^2*moment 3
def coefB(s:ℝ):ℝ:=10*s^4*moment 5
def coefC(s:ℝ):ℝ:=14*s^6*moment 7
theorem square_band {a b c i:ℝ}(H0:0 ≤ i)(H1:i ≤ a)(H2:a-b ≤ i)(H3:i ≤ a-b+c):
    a^2-2*a*b ≤ i^2 ∧ i^2 ≤ a^2-2*a*b+b^2+2*a*c:=by
  have A:0 ≤ a:=H0.trans H1
  have R:0 ≤ a-i:=sub_nonneg.mpr H1
  have B:a-i ≤ b:=by linarith
  have C0:0 ≤ b-a+i:=by linarith
  have C1:b-a+i ≤ c:=by linarith
  have T0:=mul_nonneg A C0
  have T1:=pow_le_pow_left₀ R B 2
  have T2:=mul_le_mul_of_nonneg_left C1 A
  constructor <;> nlinarith only [sq_nonneg (a-i),T0,T1,T2]

def variance (N:ℕ)(s:ℝ):ℝ:=expect N (fun x↦(insert s x)^2)-(response N s)^2
def modelVariance(N:ℕ)(s:ℝ):ℝ:=
  (coefA s)^2*(mix N 2 2-(P N 2)^2)-2*coefA s*coefB s*(mix N 2 4-P N 2*P N 4)
def errSq(N:ℕ):ℝ:=100*(moment 5)^2*mix N 4 4+168*moment 3*moment 7*mix N 2 6
def errMean(N:ℕ):ℝ:=100*(moment 5)^2*(P N 4)^2+168*moment 3*moment 7*P N 2*P N 6
theorem insert_sq_int(N:ℕ)(s:ℝ):Integrable (fun x:cartan N↦(insert s x)^2) (weylMeasure N):=by
  apply ((int_pair N 4).const_mul ((6*moment 3)^2*(N:ℝ)^2*s^4)).mono'
    (((MassPerturbation.int_insert N s).aemeasurable.pow_const 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact insertion_sq s x
theorem expect_addP {N:ℕ}{f g:cartan N→ℝ}(F:Integrable f (weylMeasure N))(G:Integrable g (weylMeasure N)):
    expect N (f+g)=expect N f+expect N g:=expect_add F G
theorem expect_subP {N:ℕ}{f g:cartan N→ℝ}(F:Integrable f (weylMeasure N))(G:Integrable g (weylMeasure N)):
    expect N (f-g)=expect N f-expect N g:=expect_sub F G
theorem original_sq_band(N:ℕ)(s:ℝ):
    (coefA s)^2*mix N 2 2-2*coefA s*coefB s*mix N 2 4 ≤ expect N (fun x↦(insert s x)^2) ∧
    expect N (fun x↦(insert s x)^2) ≤
      (coefA s)^2*mix N 2 2-2*coefA s*coefB s*mix N 2 4+s^8*errSq N:=by
  let X:=fun x:cartan N↦pair 2 x*pair 2 x
  let Y:=fun x:cartan N↦pair 2 x*pair 4 x
  let Z:=fun x:cartan N↦pair 4 x*pair 4 x
  let V:=fun x:cartan N↦pair 2 x*pair 6 x
  have J(x:cartan N):
      (coefA s)^2*X x-2*coefA s*coefB s*Y x ≤ (insert s x)^2 ∧
      (insert s x)^2 ≤ (coefA s)^2*X x-2*coefA s*coefB s*Y x+(coefB s)^2*Z x+2*coefA s*coefC s*V x:=by
    have H:=MassPerturbation.point_bounds x s
    have I:0 ≤ insert s x:=sum_nonneg (fun i _↦sum_nonneg (fun j _↦(bounds _).1))
    have T:=square_band I (a:=coefA s*pair 2 x) (b:=coefB s*pair 4 x) (c:=coefC s*pair 6 x) H.2.1 H.1 H.2.2
    unfold X Y Z V
    constructor <;> linarith only [T.1,T.2]
  have I:Integrable (fun x↦(coefA s)^2*X x) (weylMeasure N):=(mix_integrable N 2 2).const_mul _
  have K:Integrable (fun x↦2*coefA s*coefB s*Y x) (weylMeasure N):=(mix_integrable N 2 4).const_mul _
  have L:Integrable (fun x↦(coefB s)^2*Z x) (weylMeasure N):=(mix_integrable N 4 4).const_mul _
  have M:Integrable (fun x↦2*coefA s*coefC s*V x) (weylMeasure N):=(mix_integrable N 2 6).const_mul _
  have J0:=expect_mono (I.sub K) (insert_sq_int N s) (fun x↦(J x).1)
  have J1:=expect_mono (insert_sq_int N s) (((I.sub K).add L).add M) (fun x↦(J x).2)
  rw [expect_subP I K,expect_constmul,expect_constmul] at J0
  rw [expect_addP ((I.sub K).add L) M,expect_addP (I.sub K) L,expect_subP I K,
    expect_constmul,expect_constmul,expect_constmul,expect_constmul] at J1
  change _ ≤ _ ∧ _ ≤ (coefA s)^2*expect N X-2*coefA s*coefB s*expect N Y+s^8*errSq N
  refine ⟨J0,?_⟩
  unfold errSq coefA coefB coefC at *
  unfold mix X Y Z V at *
  linarith only [J1]

theorem mean_sq_band(N:ℕ)(s:ℝ):
    (coefA s)^2*(P N 2)^2-2*coefA s*coefB s*(P N 2*P N 4) ≤ (response N s)^2 ∧
    (response N s)^2 ≤ (coefA s)^2*(P N 2)^2-2*coefA s*coefB s*(P N 2*P N 4)+s^8*errMean N:=by
  have H:=MassPerturbation.band N s
  have I:0 ≤ response N s:=by
    unfold response
    exact div_nonneg (integral_nonneg (fun x↦sum_nonneg (fun i _↦sum_nonneg (fun j _↦(bounds _).1)))) (partition_pos N).le
  have T:=square_band I (a:=coefA s*P N 2) (b:=coefB s*P N 4) (c:=coefC s*P N 6) H.2.1 H.1 H.2.2
  unfold coefA coefB coefC errMean at *
  constructor <;> linarith only [T.1,T.2]
theorem connected_band (N:ℕ)(s:ℝ):
    modelVariance N s-s^8*errMean N ≤ variance N s ∧
    variance N s ≤ modelVariance N s+s^8*errSq N:=by
  have H:=original_sq_band N s
  have J:=mean_sq_band N s
  unfold modelVariance variance
  constructor <;> linarith only [H.1,H.2,J.1,J.2]
theorem modelVariance_exact{N:ℕ}(N0:0<N)(s:ℝ):
    modelVariance N s=288*(N:ℝ)^2*d N*s^4*(moment 3)^2-9600*(N:ℝ)^3*d N*s^6*moment 3*moment 5:=by
  unfold modelVariance
  rw [variance_two N0,covariance_two_four N0]
  unfold coefA coefB;ring
#print axioms original_sq_band
#print axioms connected_band
#print axioms modelVariance_exact
end AdS5CFT4.Localization.FourthMassHigher
