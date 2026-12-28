import AdS5CFT4.Localization.MassRadialGapAngle
import AdS5CFT4.Localization.MatrixGapWords
/-! # True finite-rank connected colour moments for the second integrated correlator
The variance of the quadratic gap and its covariance with the fourth gap
are not products of independent eigenvalue expectations. The first uses
the actual traceless Gaussian matrix quadratic Gram; the second uses the
independent homogeneous gamma/radial loop Ward for the full fourth gap. -/
open Real MeasureTheory Finset MvPolynomial Filter
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassPairs MassRadius MassLinear ChiralQuadratic MassLocal MatrixStein

def expect(N:ℕ)(f:cartan N→ℝ):ℝ:=(∫x,f x ∂weylMeasure N)/partition N
def mix(N p q:ℕ):ℝ:=expect N (fun x↦pair p x*pair q x)
theorem expect_pair(N p:ℕ):expect N (pair p)=P N p:=rfl
theorem mix_integrable(N p q:ℕ):Integrable (fun x:cartan N↦pair p x*pair q x) (weylMeasure N):=by
  simpa only [gapPoly_eval] using poly_pair_int (gapPoly N p) q
theorem expect_add {N:ℕ}{f g:cartan N→ℝ}(F:Integrable f (weylMeasure N))(G:Integrable g (weylMeasure N)):
    expect N (fun x↦f x+g x)=expect N f+expect N g:=by
  unfold expect;rw [integral_add F G,add_div]
theorem expect_sub {N:ℕ}{f g:cartan N→ℝ}(F:Integrable f (weylMeasure N))(G:Integrable g (weylMeasure N)):
    expect N (fun x↦f x-g x)=expect N f-expect N g:=by
  unfold expect;rw [integral_sub F G,sub_div]
theorem expect_constmul {N:ℕ}(f:cartan N→ℝ)(a:ℝ):
    expect N (fun x↦a*f x)=a*expect N f:=by unfold expect;rw [integral_const_mul,mul_div_assoc]
theorem expect_mono {N:ℕ}{f g:cartan N→ℝ}(F:Integrable f (weylMeasure N))(G:Integrable g (weylMeasure N))(H:∀x,f x ≤ g x):
    expect N f ≤ expect N g:=(div_le_div_iff_of_pos_right (partition_pos N)).2 (integral_mono F G H)
theorem pair2_center{N:ℕ}(N0:0<N)(x:cartan N):pair 2 x=2*(N:ℝ)*ChiralQuadratic.Q x:=by
  rw [pair_two,ChiralQuadratic.projected N0]
  change 2*N*R x-2*(traceX x)^2=_
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [NZ]
theorem mixed_two_two{N:ℕ}(N0:0<N):mix N 2 2=4*(N:ℝ)^2*d N*(d N+2):=by
  have H:expect N (fun x↦(ChiralQuadratic.Q x)^2)=d N*(d N+2):=by
    have T:=(ChiralQuadratic.moments N0).2
    rw [MatrixStein.measured] at T
    unfold expect
    simpa only [map_pow,ChiralQuadratic.actual N0] using T
  unfold mix
  have E(x:cartan N):pair 2 x*pair 2 x=4*(N:ℝ)^2*(ChiralQuadratic.Q x)^2:=by rw [pair2_center N0];ring
  simp_rw [E]
  rw [expect_constmul,H];ring
theorem mixed_two_four{N:ℕ}(N0:0<N):mix N 2 4=2*(N:ℝ)*(d N+4)*P N 4:=by
  have H:=gap4_recurrence N0 0
  simp only [zero_add,pow_zero,pow_one,mul_one,Nat.cast_zero,mul_zero,add_zero] at H
  rw [MatrixStein.measured,MatrixStein.measured] at H
  simp only [map_mul,gapPoly_eval,Qp,ChiralQuadratic.actual N0] at H
  change expect N (fun x↦pair 4 x*ChiralQuadratic.Q x)=(d N+4)*P N 4 at H
  unfold mix
  have E(x:cartan N):pair 2 x*pair 4 x=2*(N:ℝ)*(pair 4 x*ChiralQuadratic.Q x):=by rw [pair2_center N0];ring
  simp_rw [E]
  rw [expect_constmul,H];ring
theorem variance_two{N:ℕ}(N0:0<N):mix N 2 2-(P N 2)^2=8*(N:ℝ)^2*d N:=by
  rw [mixed_two_two N0,measured_pair_two N0]
  unfold d;ring
theorem covariance_two_four{N:ℕ}(N0:0<N):mix N 2 4-P N 2*P N 4=80*(N:ℝ)^3*d N:=by
  rw [mixed_two_four N0,measured_pair_two N0,MassQuartic.pair_four N0]
  unfold d;ring
#print axioms variance_two
#print axioms covariance_two_four
end AdS5CFT4.Localization.FourthMassHigher
