import AdS5CFT4.Perturbative.GKPFermionMonodromy
import AdS5CFT4.Perturbative.StringTransportODE

/-! Exact first response of the previously verified *ordered*
transport for scalar strength h. Actual norm-controlled Picard
equation applied twice yields an O(h²) difference remainder.
No differentiability assumption on an operator-valued topology
or formal truncation of the nonzero-h ordered series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def scaled(A:ℝ→Op E)(h x:ℝ):Op E:=h•A x

theorem scaled_term_zero(A:ℝ→Op E)(v:E)(n:ℕ)(x:ℝ):term (scaled A 0) v (n+1) x=0:=by
  simp [term,scaled]

theorem scaled_T_zero(A:ℝ→Op E)(v:E)(x:ℝ):T (scaled A 0) v x=v:=by
  unfold T
  rw [tsum_eq_single 0]
  · rfl
  · intro n H
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero H
    exact scaled_term_zero A v k x

theorem scaled_cap {A:ℝ→Op E}{K R h:ℝ}(K0:0≤K)
    (H:∀x∈Icc 0 R,‖A x‖≤K)(h1:|h|≤1)(x:ℝ)(X:x∈Icc 0 R):‖scaled A h x‖≤K:=by
  unfold scaled
  calc _≤‖h‖*‖A x‖:=ContinuousLinearMap.opNorm_smul_le _ _
       _≤1*K:=mul_le_mul (by simpa only [Real.norm_eq_abs] using h1) (H x X) (norm_nonneg _) zero_le_one
       _=_:=by ring

theorem scaled_T_bound {A:ℝ→Op E}{K R h:ℝ}(K0:0≤K)(R0:0≤R)
    (H:∀x∈Icc 0 R,‖A x‖≤K)(h1:|h|≤1)(v:E){x:ℝ}(X:x∈Icc 0 R):
    ‖T (scaled A h) v x‖≤∑'n,‖v‖*bound K R n:=by
  have U:=summable_bound v K R
  have S:Summable (fun n=>‖term (scaled A h) v n x‖):=
    .of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>uniform K0 (scaled_cap K0 H h1) v n X) U
  unfold T
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum (fun n=>uniform K0 (scaled_cap K0 H h1) v n X) U)

theorem scaled_T_integral {A:ℝ→Op E}(C:Continuous A){K R h:ℝ}(K0:0≤K)
    (H:∀x∈Icc 0 R,‖A x‖≤K)(h1:|h|≤1)(v:E){x:ℝ}(X:x∈Icc 0 R):
    T (scaled A h) v x-v=h•∫y in 0..x,A y (T (scaled A h) v y):=by
  have BC:Continuous (scaled A h):=by unfold scaled;exact C.const_smul h
  rw [picard BC K0 (scaled_cap K0 H h1) v X,add_sub_cancel_left]
  simp only [scaled,smul_apply,intervalIntegral.integral_smul]

def responseCap(E:Type*) [NormedAddCommGroup E] (v:E)(K R:ℝ):ℝ:=∑'n,‖v‖*bound K R n

theorem responseCap_nonneg(v:E){K R:ℝ}(K0:0≤K)(R0:0≤R):0≤responseCap E v K R:=
  tsum_nonneg (fun n=>mul_nonneg (norm_nonneg _) (bound_nonneg K0 R0 n))

theorem scaled_difference_bound {A:ℝ→Op E}(C:Continuous A){K R h:ℝ}(K0:0≤K)(R0:0≤R)
    (H:∀x∈Icc 0 R,‖A x‖≤K)(h1:|h|≤1)(v:E){x:ℝ}(X:x∈Icc 0 R):
    ‖T (scaled A h) v x-v‖≤|h| *(K*responseCap E v K R*R):=by
  rw [scaled_T_integral C K0 H h1 v X,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have J:‖∫y in 0..x,A y (T (scaled A h) v y)‖≤∫_y in 0..x,K*responseCap E v K R:=by
    apply intervalIntegral.norm_integral_le_of_norm_le X.1 _ intervalIntegrable_const
    apply ae_of_all
    intro y Y
    have Y0:y∈Icc 0 R:=⟨Y.1.le,Y.2.trans X.2⟩
    exact ((A y).le_opNorm _).trans
      (mul_le_mul (H y Y0) (scaled_T_bound K0 R0 H h1 v Y0) (norm_nonneg _) K0)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at J
  exact J.trans (by linarith [mul_le_mul_of_nonneg_right X.2 (mul_nonneg K0 (responseCap_nonneg v K0 R0))])

theorem scaled_remainder {A:ℝ→Op E}(C:Continuous A){K R h:ℝ}(K0:0≤K)(R0:0≤R)
    (H:∀x∈Icc 0 R,‖A x‖≤K)(h1:|h|≤1)(v:E){x:ℝ}(X:x∈Icc 0 R):
    ‖T (scaled A h) v x-v-h•(∫y in 0..x,A y v)‖≤|h|^2*(K^2*responseCap E v K R*R^2):=by
  have BC:Continuous (scaled A h):=by unfold scaled;exact C.const_smul h
  have V:ContinuousOn (T (scaled A h) v) (uIcc 0 x):=by
    rw [uIcc_of_le X.1]
    exact (continuous_T BC K0 (scaled_cap K0 H h1) v).mono (Icc_subset_Icc le_rfl X.2)
  have J:IntervalIntegrable (fun y=>A y (T (scaled A h) v y)) volume 0 x:=
    (C.continuousOn.clm_apply V).intervalIntegrable
  have L:IntervalIntegrable (fun y=>A y v) volume 0 x:=(C.clm_apply continuous_const).intervalIntegrable _ _
  rw [scaled_T_integral C K0 H h1 v X,←smul_sub,←intervalIntegral.integral_sub J L]
  simp_rw [←map_sub]
  rw [norm_smul,Real.norm_eq_abs]
  have Q:‖∫y in 0..x,A y (T (scaled A h) v y-v)‖≤∫_y in 0..x,K*(|h| *(K*responseCap E v K R*R)):=by
    apply intervalIntegral.norm_integral_le_of_norm_le X.1 _ intervalIntegrable_const
    apply ae_of_all
    intro y Y
    have Y0:y∈Icc 0 R:=⟨Y.1.le,Y.2.trans X.2⟩
    exact ((A y).le_opNorm _).trans
      (mul_le_mul (H y Y0) (scaled_difference_bound C K0 R0 H h1 v Y0) (norm_nonneg _) K0)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at Q
  calc _≤|h| *(x*(K*(|h| *(K*responseCap E v K R*R)))):=mul_le_mul_of_nonneg_left Q (abs_nonneg _)
       _≤|h| *(R*(K*(|h| *(K*responseCap E v K R*R)))):=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right X.2 (by positivity [responseCap_nonneg v K0 R0])) (abs_nonneg _)
       _=_:=by ring

theorem actual_scaled_response {A:ℝ→Op E}(C:Continuous A)(v:E){x:ℝ}(X:0≤x):
    HasDerivAt (fun h=>T (scaled A h) v x) (∫t in 0..x,A t v) 0:=by
  obtain ⟨M,H⟩:=isCompact_Icc (a:=0) (b:=x) |>.bddAbove_image C.norm.continuousOn
  let K:=max 0 M
  have K0:0≤K:=le_max_left _ _
  have Z:∀y∈Icc 0 x,‖A y‖≤K:=fun y Y=>(H ⟨y,Y,rfl⟩).trans (le_max_right _ _)
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero,scaled_T_zero,Real.norm_eq_abs]
  let D:=K^2*responseCap E v K x*x^2
  have D0:0≤D:=by unfold D;positivity [responseCap_nonneg v K0 X]
  have V:Tendsto (fun h:ℝ=>|h| *D) (𝓝 0) (𝓝 0):=by
    simpa using (continuous_abs.tendsto (0:ℝ)).mul_const D
  apply squeeze_zero' (Eventually.of_forall (fun _=>by positivity)) _ V
  have E1:∀ᶠ h:ℝ in 𝓝 0,|h|<1:=continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [E1] with h Hh
  by_cases G:h=0
  · subst h;simp
  · have Q:=scaled_remainder C K0 X Z Hh.le v (show x∈Icc 0 x from ⟨X,le_rfl⟩)
    calc _≤|h|⁻¹*(|h|^2*D):=mul_le_mul_of_nonneg_left Q (inv_nonneg.mpr (abs_nonneg _))
         _=_:=by field_simp [abs_ne_zero.mpr G] <;>ring

#print axioms scaled_remainder
#print axioms actual_scaled_response
end AdS5CFT4.Perturbative.GKP.Lame
