import AdS5CFT4.Perturbative.MirrorLargeLengthCore
import AdS5CFT4.Perturbative.MirrorDrivingBounds

/-! Full original mirror one-particle F-term integral at fixed finite g,
large physical length L=R². The nonzero-momentum tail has a true gap;
local Gaussian calculation alone is not sufficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def mirrorFMode(A:ℝ→ℝ)(g:ℝ)(Q:ℕ)(R v:ℝ):ℝ:=A v*exp (-R^2*mirrorGap g Q v)
def mirrorFNear(A:ℝ→ℝ)(g:ℝ)(Q:ℕ)(d R v:ℝ):ℝ:=if |v|≤d then mirrorFMode A g Q R v else 0
def mirrorFFar(A:ℝ→ℝ)(g:ℝ)(Q:ℕ)(d R v:ℝ):ℝ:=if |v|≤d then 0 else mirrorFMode A g Q R v

theorem gap_exp_L1{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q):Integrable (fun v=>exp (-mirrorGap g Q v)):=by
  have E: (fun v=>exp (-mirrorGap g Q v)) = fun v=>exp (mirrorEnergy g Q 0)*mirrorWeight g Q 1 v:=by
    funext v
    unfold mirrorGap mirrorWeight
    rw [Nat.cast_one,neg_one_mul,←exp_add]
    congr 1
    ring
  rw [E]
  exact (mirror_weight_L1 G N (by norm_num:1≤1)).const_mul _

theorem mirrorFMode_meas{A:ℝ→ℝ}(M:Measurable A)(g:ℝ)(Q:ℕ)(R:ℝ):Measurable (mirrorFMode A g Q R):=by
  unfold mirrorFMode
  exact M.mul (continuous_exp.measurable.comp (measurable_const.mul (mirrorGap_cont g Q).measurable))

theorem mirrorFMode_bound{A:ℝ→ℝ}{g:ℝ}(G:0<g){Q:ℕ}{R C:ℝ}(R0:1≤R)
    (B:∀v,|A v|≤C)(v:ℝ):‖mirrorFMode A g Q R v‖≤C*exp (-mirrorGap g Q v):=by
  unfold mirrorFMode
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  have Z:1≤R^2:=by nlinarith
  exact mul_le_mul (B _) (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right Z (mirrorGap_nonneg G Q v)]))
    (exp_pos _).le ((abs_nonneg _).trans (B v))

theorem mirrorFMode_L1{A:ℝ→ℝ}(M:Measurable A){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){R C:ℝ}(R0:1≤R)
    (B:∀v,|A v|≤C):Integrable (mirrorFMode A g Q R):=
  ((gap_exp_L1 G N).const_mul C).mono' (mirrorFMode_meas M g Q R).aestronglyMeasurable (ae_of_all _ (mirrorFMode_bound G R0 B))

theorem mirrorFNear_L1{A:ℝ→ℝ}(M:Measurable A){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){d R C:ℝ}(R0:1≤R)
    (B:∀v,|A v|≤C):Integrable (mirrorFNear A g Q d R):=by
  apply (mirrorFMode_L1 M G N R0 B).norm.mono'
  · exact (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (mirrorFMode_meas M g Q R) measurable_const).aestronglyMeasurable
  · exact ae_of_all _ (fun v=>by unfold mirrorFNear;split_ifs <;>simp)

theorem mirrorFFar_L1{A:ℝ→ℝ}(M:Measurable A){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){d R C:ℝ}(R0:1≤R)
    (B:∀v,|A v|≤C):Integrable (mirrorFFar A g Q d R):=by
  apply (mirrorFMode_L1 M G N R0 B).norm.mono'
  · exact (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const (mirrorFMode_meas M g Q R)).aestronglyMeasurable
  · exact ae_of_all _ (fun v=>by unfold mirrorFFar;split_ifs <;>simp)

theorem mirror_F_near_scale(A:ℝ→ℝ)(g:ℝ)(Q:ℕ)(d:ℝ){R:ℝ}(R0:0<R):
    (∫x:ℝ,mirrorNear A g Q d R x)=R*(∫v:ℝ,mirrorFNear A g Q d R v):=by
  have E:mirrorNear A g Q d R=fun x=>mirrorFNear A g Q d R (R⁻¹*x):=by
    funext x
    unfold mirrorNear mirrorFNear mirrorFMode
    rw [show R⁻¹*x=x/R by ring]
  rw [E,Measure.integral_comp_mul_left (mirrorFNear A g Q d R) R⁻¹,inv_inv,abs_of_pos R0,smul_eq_mul]

theorem far_exp_gap{g:ℝ}(G:0<g)(Q:ℕ){d v:ℝ}(D0:0<d)(D:d≤|v|):
    mirrorGap g Q d≤mirrorGap g Q v:=by
  unfold mirrorGap
  apply sub_le_sub_right
  exact mirrorEnergy_mono_radius G (by
    have T:=pow_le_pow_left₀ D0.le D 2
    rw [sq_abs] at T
    linarith)

theorem mirror_far_integral_bound{A:ℝ→ℝ}{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){d R C:ℝ}(D0:0<d)(R0:1≤R)
    (C0:0≤C)(B:∀v,|A v|≤C):
    |∫v:ℝ,mirrorFFar A g Q d R v|≤C*exp (-(R^2-1)*mirrorGap g Q d)*(∫v:ℝ,exp (-mirrorGap g Q v)):=by
  let K:=C*exp (-(R^2-1)*mirrorGap g Q d)
  have T:0≤R^2-1:=by nlinarith
  have H:∀ᵐ v:ℝ ∂volume,‖mirrorFFar A g Q d R v‖≤K*exp (-mirrorGap g Q v):=by
    apply ae_of_all
    intro v
    unfold mirrorFFar
    split_ifs with D
    · rw [norm_zero];unfold K;positivity
    · unfold mirrorFMode
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      calc
        _≤C*exp (-R^2*mirrorGap g Q v):=mul_le_mul_of_nonneg_right (B _) (exp_pos _).le
        _=C*exp (-(R^2-1)*mirrorGap g Q v)*exp (-mirrorGap g Q v):=by
          rw [mul_assoc,←exp_add];congr 2;ring
        _≤_:=by
          unfold K
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
            nlinarith [mul_le_mul_of_nonneg_left (far_exp_gap G Q D0 (le_of_not_ge D)) T])) C0) (exp_pos _).le
  have K0:=norm_integral_le_of_norm_le ((gap_exp_L1 G N).const_mul K) H
  rw [Real.norm_eq_abs,integral_const_mul] at K0
  exact K0

theorem scaled_exp_tail(d:ℝ)(D:0<d):
    Tendsto (fun R:ℝ=>R*exp (-(R^2-1)*d)) atTop (𝓝 0):=by
  have T:=((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_id (α:=ℝ)).const_mul_atTop D)).const_mul (exp d/d)
  rw [mul_zero] at T
  have U:Tendsto (fun R:ℝ=>R*exp (-(R-1)*d)) atTop (𝓝 0):=by
    apply T.congr
    intro R
    change exp d/d*((d*R)^1*exp (-(d*R)))=_
    rw [pow_one,show -(R-1)*d=d+ -(d*R) by ring,exp_add]
    field_simp [D.ne'] <;>ring
  apply squeeze_zero' _ _ U
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R R0
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R R0
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by linarith)
    nlinarith [mul_nonneg D.le (show 0≤R^2-R by nlinarith)]

theorem actual_mirror_far_negligible{A:ℝ→ℝ}{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q){d C:ℝ}(D0:0<d)
    (C0:0≤C)(B:∀v,|A v|≤C):
    Tendsto (fun R:ℝ=>R*(∫v:ℝ,mirrorFFar A g Q d R v)) atTop (𝓝 0):=by
  have D:0<mirrorGap g Q d:=mirrorGap_positive G Q D0.ne'
  have T:=(scaled_exp_tail _ D).const_mul (C*(∫v:ℝ,exp (-mirrorGap g Q v)))
  rw [mul_zero] at T
  apply squeeze_zero_norm' _ T
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R R0
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by linarith : 0≤R)]
  calc
    _≤R*(C*exp (-(R^2-1)*mirrorGap g Q d)*(∫v:ℝ,exp (-mirrorGap g Q v))):=
      mul_le_mul_of_nonneg_left (mirror_far_integral_bound G N D0 R0 C0 B) (by linarith)
    _=_:=by ring

theorem actual_mirror_F_saddle{A:ℝ→ℝ}(M:Measurable A)(H:ContinuousAt A 0){g:ℝ}(G:0<g){Q:ℕ}(N:0<Q)
    {C:ℝ}(C0:0≤C)(B:∀v,|A v|≤C):
    Tendsto (fun R:ℝ=>R*(∫v:ℝ,mirrorFMode A g Q R v)) atTop (𝓝 (A 0*sqrt (π/gapCurvature g Q))):=by
  obtain ⟨d,D0,D⟩:=actual_gap_near_lower G N
  have T:=(mirrorNear_integral M H G N D0 D C0 B).add (actual_mirror_far_negligible G N D0 C0 B)
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R R0
  rw [mirror_F_near_scale A g Q d (by linarith : 0<R)]
  have I:mirrorFMode A g Q R=(mirrorFNear A g Q d R)+(mirrorFFar A g Q d R):=by
    funext v
    unfold mirrorFNear mirrorFFar
    by_cases P:|v|≤d <;> simp [P]
  rw [I]
  change (R*(∫v:ℝ,mirrorFNear A g Q d R v))+R*(∫v:ℝ,mirrorFFar A g Q d R v)=R*(∫v:ℝ,mirrorFNear A g Q d R v+mirrorFFar A g Q d R v)
  rw [integral_add (mirrorFNear_L1 M G N R0 B) (mirrorFFar_L1 M G N R0 B)]
  ring

#print axioms actual_mirror_F_saddle
end AdS5CFT4.Perturbative.MagnonRep.Mirror
