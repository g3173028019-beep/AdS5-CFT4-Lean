import AdS5CFT4.Localization.FourthMassHigherKernel
import AdS5CFT4.Localization.FourthMassHigherVariance
/-! # Actual measured fourth insertion through the third coupling term
A global all-Cartan Barnes bracket controls the remainder by the
true eighth-gap moment. Combine with the separately measured
connected variance; no expansion of a logarithm after truncating
the eigenvalue domain is assumed. -/
open Real MeasureTheory Finset Filter Set
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassKernel MassCurvature MassCoupling MassPairs MassAction MassHessian MassLinear MassEnvelope ChiralQuadratic
open AdS5CFT4.SUSY.SphereFourth

def modelMean(N:ℕ)(s:ℝ):ℝ:=
  contact N-120*s^2*moment 5*P N 2+420*s^4*moment 7*P N 4-1008*s^6*moment 9*P N 6
def errL4(N:ℕ):ℝ:=1980*moment 11*P N 8
theorem point_higher_mean{N:ℕ}(s:ℝ)(x:cartan N):
    contact N-120*s^2*moment 5*pair 2 x+420*s^4*moment 7*pair 4 x-1008*s^6*moment 9*pair 6 x ≤ L4 s x 0 ∧
    L4 s x 0 ≤ contact N-120*s^2*moment 5*pair 2 x+420*s^4*moment 7*pair 4 x-1008*s^6*moment 9*pair 6 x+
       1980*s^8*moment 11*pair 8 x:=by
  let F(i j:Fin N):ℝ:=12*moment 3-120*s^2*moment 5*(x i-x j)^2+420*s^4*moment 7*(x i-x j)^4-
    1008*s^6*moment 9*(x i-x j)^6
  let G(i j:Fin N):ℝ:=1980*s^8*moment 11*(x i-x j)^8
  have H(i j:Fin N):F i j ≤ K2 (gap s x i j)∧K2 (gap s x i j) ≤ F i j+G i j:=by
    have E:=kernel_higher (gap s x i j)
    unfold F G gap at *
    constructor <;>linarith only [E.1,E.2]
  have lo:=sum_le_sum (s:=univ) (fun i _↦sum_le_sum (s:=univ) (fun j _↦(H i j).1))
  have hi:=sum_le_sum (s:=univ) (fun i _↦sum_le_sum (s:=univ) (fun j _↦(H i j).2))
  dsimp only [F,G] at lo hi
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo hi
  unfold L4 contact pair
  simp only [K2_zero,add_zero]
  constructor <;>linarith only [lo,hi]

theorem const_int(N:ℕ)(a:ℝ):Integrable (fun _:cartan N↦a) (weylMeasure N):=by
  simpa only [zero_mul,exp_zero,mul_one] using (size_exp N 0).const_mul a
theorem expect_const(N:ℕ)(a:ℝ):expect N (fun _:cartan N↦a)=a:=by
  have H:(∫_:cartan N,a ∂weylMeasure N)=a*partition N:=by
    rw [←measure_one N,←integral_const_mul];simp only [mul_one]
  unfold expect
  rw [H,mul_div_cancel_right₀ _ (partition_pos N).ne']
theorem four_int(N:ℕ)(s:ℝ):Integrable (fun x:cartan N↦L4 s x 0) (weylMeasure N):=by
  have M:Measurable (fun x:cartan N↦L4 s x 0):=by unfold L4 gap;fun_prop
  apply (const_int N (bound N)).mono' M.aestronglyMeasurable
  filter_upwards with x
  rw [norm_eq_abs];exact four_bound s x 0
set_option maxHeartbeats 400000 in
theorem actual_four_mean(N:ℕ)(s:ℝ):
    modelMean N s ≤ expect N (fun x↦L4 s x 0) ∧
    expect N (fun x↦L4 s x 0) ≤ modelMean N s+s^8*errL4 N:=by
  let A:=120*s^2*moment 5
  let B:=420*s^4*moment 7
  let C:=1008*s^6*moment 9
  let D:=1980*s^8*moment 11
  let f:cartan N→ℝ:=((fun _:cartan N↦contact N)-(fun x↦A*pair 2 x))+(fun x↦B*pair 4 x)-(fun x↦C*pair 6 x)
  have I:=const_int N (contact N)
  have J:=(int_pair N 2).const_mul A
  have K:=(int_pair N 4).const_mul B
  have L:=(int_pair N 6).const_mul C
  have M:=(int_pair N 8).const_mul D
  have F:Integrable f (weylMeasure N):=((I.sub J).add K).sub L
  have h0:=expect_mono F (four_int N s) (fun x↦(point_higher_mean s x).1)
  have h1:=expect_mono (four_int N s) (F.add M) (fun x↦(point_higher_mean s x).2)
  have E:expect N f=modelMean N s:=by
    unfold f modelMean
    rw [expect_subP ((I.sub J).add K) L,expect_addP (I.sub J) K,expect_subP I J,
      expect_const,expect_constmul,expect_constmul,expect_constmul,expect_pair,expect_pair,expect_pair]
  rw [E] at h0
  rw [expect_addP F M,E,expect_constmul,expect_pair] at h1
  exact ⟨h0,by unfold errL4 D at *;linarith only [h1]⟩

theorem actual_decomposition(N:ℕ)(s:ℝ):
    W N s=expect N (fun x↦L4 s x 0)+3*variance N s:=by
  rw [AdS5CFT4.SUSY.SphereFourth.actual,z₄]
  rw [integral_add ((insert_sq_int N s).const_mul 3) (four_int N s),integral_const_mul]
  unfold variance expect
  ring
#print axioms actual_four_mean
#print axioms actual_decomposition
end AdS5CFT4.Localization.FourthMassHigher
