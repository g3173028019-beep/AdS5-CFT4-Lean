import AdS5CFT4.Localization.MassWilsonFourthCircle
import AdS5CFT4.Localization.WilsonTripleSUWeakTaylor
/-! Genuine simultaneous ordinary winding and weak mass scale.
At each physical weak s, the circle source is t=2πs. Retain the
actual second divided centered Wilson insertion and independent
true divided Barnes fourth/second mass jets. Uniform exponential
polynomial bounds permit moving test-function DCT. -/
noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson.Moving
open MassKernel MassAction MassPairs MassLinear MassEnvelope
open AdS5CFT4.SUSY.SphereFourth

def ts(s:ℝ):ℝ:=2*π*s
def D(N:ℕ)(s:ℝ)(x:cartan N):ℝ:=WilsonTriple.divided N (ts s) x
def D0{N:ℕ}(x:cartan N):ℝ:=WilsonTriple.limitQ x
def IV{N:ℕ}(s:ℝ)(x:cartan N):ℝ:=insert s x/s^2
def FV{N:ℕ}(s:ℝ)(x:cartan N):ℝ:=(3*(insert s x)^2+L4 s x 0-contact N)/s^2
def I0{N:ℕ}(x:cartan N):ℝ:=6*moment 3*pair 2 x
def F0{N:ℕ}(x:cartan N):ℝ:= -120*moment 5*pair 2 x

lemma ts_ne{s:ℝ}(S:s≠0):ts s≠0:=mul_ne_zero (by positivity [pi_pos]) S
theorem ts_tendsto:Tendsto ts (𝓝[≠] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H:Continuous ts:=by unfold ts;fun_prop
    simpa [ts] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact ts_ne S
theorem D_limit{N:ℕ}(N0:0<N)(x:cartan N):
    Tendsto (fun s↦D N s x) (𝓝[≠] 0) (𝓝 (D0 x)):=
  (WilsonTriple.div_pointwise N0 x).comp ts_tendsto
theorem I_limit{N:ℕ}(x:cartan N):Tendsto (fun s↦IV s x) (𝓝[≠] 0) (𝓝 (I0 x)):=
  curvature_scaled_point x
theorem F_limits{N:ℕ}(x:cartan N):Tendsto (fun s↦FV s x) (𝓝[≠] 0) (𝓝 (F0 x)):=by
  let c:= (420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2)*pair 4 x
  have H:Continuous (fun s:ℝ↦F0 x+c*s^2):=by fun_prop
  have T:Tendsto (fun s:ℝ↦F0 x+c*s^2) (𝓝[≠] 0) (𝓝 (F0 x)):=by
    simpa using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [self_mem_nhdsWithin] with s S
    have J:=(full_band s x).1
    unfold FV F0 E₂ at *
    apply (le_div_iff₀ (sq_pos_of_ne_zero S)).mpr
    linarith [J]
  · filter_upwards [self_mem_nhdsWithin] with s S
    have J:=(full_band s x).2
    unfold FV F0 E₂ E₄ c at *
    apply (div_le_iff₀ (sq_pos_of_ne_zero S)).mpr
    linarith [J]

def coefI(N:ℕ):ℝ:=6*moment 3*(N:ℝ)^2
def coefF(N:ℕ):ℝ:=(120*moment 5+420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2)*(N:ℝ)^2
theorem coefI_nn(N:ℕ):0≤coefI N:=by unfold coefI;positivity [moment_nn 3]
theorem coefF_nn(N:ℕ):0≤coefF N:=by unfold coefF;positivity [moment_nn 3,moment_nn 5,moment_nn 7]
theorem Iv_bound{N:ℕ}(x:cartan N){s:ℝ}(S:s≠0):
    |IV s x|≤coefI N*exp (8*size x):=by
  unfold IV coefI
  rw [abs_of_nonneg (div_nonneg (insert_nonnegative s x) (sq_nonneg s))]
  have H:insert s x/s^2≤6*moment 3*pair 2 x:=
    (div_le_iff₀ (sq_pos_of_ne_zero S)).mpr (by linarith [(Localization.MassPerturbation.point_bounds x s).2.1])
  refine H.trans ?_
  have B:=mul_le_mul_of_nonneg_left (pair_bound x) (by positivity [moment_nn 3]:0≤6*moment 3)
  refine B.trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [size_nonneg x])) (by positivity [moment_nn 3])

theorem Fv_bound{N:ℕ}(x:cartan N){s:ℝ}(S:s≠0)(S1:|s|≤1):
    |FV s x|≤coefF N*exp (8*size x):=by
  have H1: F0 x≤FV s x:=by
    unfold FV F0
    apply (le_div_iff₀ (sq_pos_of_ne_zero S)).mpr
    have H:=(full_band s x).1
    unfold E₂ at H
    linarith [H]
  let c:=420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2
  have C:0≤c:=by unfold c;positivity [moment_nn 3,moment_nn 7]
  have H2:FV s x≤F0 x+c*s^2*pair 4 x:=by
    unfold FV F0
    apply (div_le_iff₀ (sq_pos_of_ne_zero S)).mpr
    have H:=(full_band s x).2
    unfold E₂ E₄ c at *
    linarith [H]
  have B1:120*moment 5*pair 2 x≤120*moment 5*((N:ℝ)^2*exp (8*size x)):=by
    apply mul_le_mul_of_nonneg_left _ (by positivity [moment_nn 5])
    refine (pair_bound x).trans ?_
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [size_nonneg x])) (sq_nonneg _)
  have B2:c*s^2*pair 4 x≤c*((N:ℝ)^2*exp (8*size x)):=by
    have J:s^2≤1:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) S1 2
    calc
      _≤c*pair 4 x:=by exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right C J) (pair_four_nonneg x)
      _≤_:=mul_le_mul_of_nonneg_left (pair_four_bound x) C
  have E:coefF N*exp (8*size x)=120*moment 5*((N:ℝ)^2*exp (8*size x))+c*((N:ℝ)^2*exp (8*size x)):=by
    unfold coefF c;ring
  have P:0≤c*((N:ℝ)^2*exp (8*size x)):=by positivity
  have Fneg:F0 x≤0:=by unfold F0;have B:=pair_nonnegative x;have M:=moment_nn 5;nlinarith
  rw [abs_le,E]
  unfold F0 at H1
  have J:0≤120*moment 5*((N:ℝ)^2*exp (8*size x)):=by positivity [moment_nn 5]
  constructor <;> linarith [H1,H2,Fneg,B1,B2,P,J]

theorem D_meas(N:ℕ)(s:ℝ):Measurable (D N s):=WilsonTriple.divided_meas N _
theorem IV_meas(N:ℕ)(s:ℝ):Measurable (IV (N:=N) s):=by
  unfold IV
  exact (show Measurable (insert (N:=N) s) by unfold MassAction.insert gap;fun_prop).div_const _
theorem FV_meas(N:ℕ)(s:ℝ):Measurable (FV (N:=N) s):=by
  unfold FV
  have H(x:cartan N):3*(MassAction.insert s x)^2+L4 s x 0=F4 s 0 x:=by simp [F4,MassHessian.F]
  simp_rw [H]
  exact ((meas_F4 N s 0).sub_const _).div_const _

theorem small:∀ᶠ s:ℝ in 𝓝[≠] 0,s≠0 ∧ |s|≤1 ∧ |ts s|≤1:=by
  have H:Tendsto ts (𝓝[≠] 0) (𝓝 0):=ts_tendsto.mono_right nhdsWithin_le_nhds
  have J:Tendsto (fun s:ℝ↦s) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have SA:∀ᶠ s:ℝ in 𝓝[≠] 0,|s|<1:=J.abs.eventually (Iio_mem_nhds (by norm_num))
  have SB:∀ᶠ s:ℝ in 𝓝[≠] 0,|ts s|<1:=H.abs.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,SA,SB] with s S A B
  exact ⟨S,A.le,B.le⟩
#print axioms F_limits
#print axioms Fv_bound
end AdS5CFT4.Localization.MassWilson.Moving
