import AdS5CFT4.Localization.MassWilsonFourthMovingCenter
/-! Actual physical winding-one weak λ coefficient for the connected
fourth mass variation of the circular Wilson expectation, at every
fixed finite N. Both original integrations move jointly and are
not replaced by the fixed-t weak approximation. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson.Moving
open MassKernel MassPairs MassRadius

theorem pair_Q{N:ℕ}(N0:0<N)(x:cartan N):pair 2 x=2*N*WilsonTriple.Q x:=by
  rw [pair_two]
  change 2*(N:ℝ)*R x-2*(traceX x)^2=_
  rw [WilsonTriple.radial_split N0 x,AnnularCenter.center_read]
  unfold traceX
  rw [mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg N)]
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [P]
  <;>ring

theorem D0_mean{N:ℕ}(N0:0<N):
    mean N D0=WilsonTriple.qMoment N 1/(2*N):=by
  unfold D0 WilsonTriple.limitQ mean WilsonTriple.qMoment WilsonTriple.avg
  simp only [pow_one,integral_div]
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [(partition_pos N).ne',P]
theorem F0_mean{N:ℕ}(N0:0<N):
    mean N F0=(-120*moment 5)*(2*N)*WilsonTriple.qMoment N 1:=by
  unfold F0
  simp_rw [pair_Q N0,←mul_assoc,mean_scale]
  simp only [WilsonTriple.qMoment,pow_one]
  rfl
theorem DF0_mean{N:ℕ}(N0:0<N):
    mean N (fun x↦D0 x*F0 x)= -120*moment 5*WilsonTriple.qMoment N 2:=by
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have E(x:cartan N):D0 x*F0 x=(-120*moment 5)*(WilsonTriple.Q x)^2:=by
    unfold D0 WilsonTriple.limitQ F0
    rw [pair_Q N0]
    field_simp [P]
    <;>ring
  simp_rw [E,mean_scale]
  rfl
theorem exact_covariance{N:ℕ}(N0:0<N):
    mean N (fun x↦D0 x*F0 x)-mean N D0*mean N F0= -240*((N:ℝ)^2-1)*moment 5:=by
  obtain ⟨Q1,Q2,_⟩:=WilsonTriple.actual_q_cumulant_moments N0
  rw [D0_mean N0,F0_mean N0,DF0_mean N0,Q1,Q2]
  unfold WilsonTriple.dimSU
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [P]
  <;>ring

theorem normS_limit{N:ℕ}(N0:0<N):
    Tendsto (normS N) (𝓝[≠] 0) (𝓝 1):=by
  have T:=ts_tendsto.mono_right nhdsWithin_le_nhds
  unfold normS
  simpa using ((T.pow 2).mul (meanD_limit N0)).const_add (1:ℝ)
theorem CF_limit{N:ℕ}(N0:0<N):
    Tendsto (CF N) (𝓝[≠] 0) (𝓝 (-240*((N:ℝ)^2-1)*moment 5)):=by
  have T:=((meanDF_limit N0).sub ((meanD_limit N0).mul (meanF_limit N))).div (normS_limit N0) (by norm_num: (1:ℝ)≠0)
  rw [div_one,exact_covariance N0] at T
  apply T.congr'
  filter_upwards with z
  rfl
theorem CI_limit{N:ℕ}(N0:0<N):
    Tendsto (CI N) (𝓝[≠] 0) (𝓝 (mean N (fun x↦D0 x*I0 x)-mean N D0*mean N I0)):=by
  have T:=((meanDI_limit N0).sub ((meanD_limit N0).mul (meanI_limit N))).div (normS_limit N0) (by norm_num: (1:ℝ)≠0)
  rw [div_one] at T
  apply T.congr'
  filter_upwards with z
  rfl

theorem moving_fourth_limit{N:ℕ}(N0:0<N):
    Tendsto (fun s↦circleFourth N0 true s (ts s)/(s^2*(ts s)^2)) (𝓝[≠] 0)
      (𝓝 (-240*((N:ℝ)^2-1)*moment 5)):=by
  have S:Tendsto (fun s:ℝ↦s) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have V:=ts_tendsto.mono_right nhdsWithin_le_nhds
  have T:=(CF_limit N0).sub ((((S.pow 2).mul (CI_limit N0)).mul
    (((meanI_limit N).const_mul 2).add ((V.pow 2).mul (CI_limit N0)))).const_mul 3)
  simp only [zero_pow (by decide:2≠0),zero_mul,mul_zero,sub_zero] at T
  apply T.congr'
  filter_upwards [small] with s ⟨S,S1,S2⟩
  rw [actual_moving_formula N0 S S1 S2]
  ring

def lam(N:ℕ)(s:ℝ):ℝ:=16*π^2*N*s^2
theorem physical_lambda_fourth{N:ℕ}(N0:0<N):
    Tendsto (fun s↦circleFourth N0 true s (ts s)/(lam N s)^2) (𝓝[≠] 0)
      (𝓝 (-15*((N:ℝ)^2-1)*moment 5/(4*π^2*N^2))):=by
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have T:=(moving_fourth_limit N0).const_mul (1/(64*π^2*(N:ℝ)^2))
  have E:1/(64*π^2*(N:ℝ)^2)*(-240*((N:ℝ)^2-1)*moment 5)=
      -15*((N:ℝ)^2-1)*moment 5/(4*π^2*N^2):=by field_simp [P,pi_ne_zero];ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  unfold lam ts
  field_simp [P,pi_ne_zero,show s≠0 from S]
  <;>ring
#print axioms exact_covariance
#print axioms physical_lambda_fourth
end AdS5CFT4.Localization.MassWilson.Moving
