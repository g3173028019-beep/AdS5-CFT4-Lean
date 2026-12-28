import AdS5CFT4.Perturbative.GKPShortRegge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
/-! # The actual classical folded branch at fixed physical spin.
The exact measured spin is strictly monotone in the positive radial
amplitude, continuous onto all positive spins, and fixes a unique short
branch as the tension grows. No quantum Konishi state is inferred from a
classical fixed-spin extrapolation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Short
open Real Set MeasureTheory Filter
open scoped Topology Interval
def scale (q θ:ℝ):ℝ:=Real.sqrt (1+q^2)/c q θ
def spinProfile (q θ:ℝ):ℝ:=q^2*sin θ^2*scale q θ
def spinCurve (q:ℝ):ℝ:=2/π*quarter (spinProfile q)
theorem scale_pos (q θ:ℝ):0<scale q θ:=by unfold scale;positivity [c_pos q θ]
theorem scale_sq (q θ:ℝ):(scale q θ)^2=(1+q^2)/(1+q^2*sin θ^2):=by
  unfold scale
  rw [div_pow,Real.sq_sqrt (by positivity),c_sq]
  unfold r;rw [mul_pow]
theorem scale_ge_one (q θ:ℝ):1≤scale q θ:=by
  rw [←sq_le_sq₀ (by norm_num:(0:ℝ)≤1) (scale_pos q θ).le,one_pow,scale_sq]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg q) (show 0≤1-sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (cos θ)])]
theorem scale_mono {q v:ℝ} (Q:0≤q) (H:q≤v) (θ:ℝ):scale q θ≤scale v θ:=by
  rw [←sq_le_sq₀ (scale_pos q θ).le (scale_pos v θ).le,scale_sq,scale_sq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have A:q^2≤v^2:=(sq_le_sq₀ Q (Q.trans H)).mpr H
  have B:0≤1-sin θ^2:=by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr A) B]
theorem profile_cont (q:ℝ):Continuous (spinProfile q):=by
  unfold spinProfile scale
  exact (continuous_const.mul (Real.continuous_sin.pow 2)).mul (continuous_const.div (cont_c q) (fun θ=>(c_pos q θ).ne'))
theorem curve_cont:Continuous spinCurve:=by
  unfold spinCurve quarter
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p:ℝ×ℝ=>spinProfile p.1 p.2)
  unfold spinProfile scale c r
  fun_prop (disch:=intro p;positivity)
theorem curve_zero:spinCurve 0=0:=by simp [spinCurve,quarter,spinProfile]
theorem curve_lower (q:ℝ):q^2/2≤spinCurve q:=by
  have E:(∫ θ in 0..π/2,q^2*sin θ^2)≤quarter (spinProfile q):=by
    unfold quarter
    apply intervalIntegral.integral_mono_on (by positivity)
      ((show Continuous (fun θ:ℝ=>q^2*sin θ^2) by fun_prop).intervalIntegrable _ _)
      ((profile_cont q).intervalIntegrable _ _)
    intro θ _
    unfold spinProfile
    exact (mul_le_mul_of_nonneg_left (scale_ge_one q θ) (by positivity)).trans' (by simp)
  rw [intervalIntegral.integral_const_mul] at E
  change q^2*quarter (fun θ=>sin θ^2)≤_ at E
  rw [sin2_quarter] at E
  unfold spinCurve
  have A:=mul_le_mul_of_nonneg_left E (by positivity:(0:ℝ)≤2/π)
  have Z:2/π*(q^2*(π/4))=q^2/2:=by field_simp [pi_ne_zero];ring
  simpa only [Z] using A
theorem curve_strict:StrictMonoOn spinCurve (Ici 0):=by
  intro q Q v V H
  have F:0<quarter (fun θ=>spinProfile v θ-spinProfile q θ):=by
    unfold quarter
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((profile_cont v).sub (profile_cont q)).intervalIntegrable _ _)
      (a:=0) (b:=π/2)
    · intro θ T
      have P:0<sin θ:=Real.sin_pos_of_pos_of_lt_pi T.1 (by linarith [T.2,pi_pos])
      have A:q^2<v^2:=(sq_lt_sq₀ Q V).mpr H
      unfold spinProfile
      apply sub_pos.mpr
      calc
        q^2*sin θ^2*scale q θ≤q^2*sin θ^2*scale v θ:=
          mul_le_mul_of_nonneg_left (scale_mono Q H.le θ) (by positivity)
        _<v^2*sin θ^2*scale v θ:=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right A (sq_pos_of_pos P)) (scale_pos v θ)
    · positivity
  unfold quarter at F
  rw [intervalIntegral.integral_sub ((profile_cont v).intervalIntegrable _ _) ((profile_cont q).intervalIntegrable _ _)] at F
  unfold spinCurve quarter
  exact mul_lt_mul_of_pos_left (sub_pos.mp F) (by positivity)
theorem actual_spin_curve {T q:ℝ} (HT:T≠0) (Q:0<q) (t:ℝ):
    spin T q t/T=spinCurve q:=by
  unfold spinCurve
  have E:(quarter (spinProfile q))=(q^2*Real.sqrt (1+q^2))*quarter (fun θ=>sin θ^2/c q θ):=by
    unfold quarter spinProfile scale
    simp_rw [show ∀θ:ℝ,q^2*sin θ^2*(Real.sqrt (1+q^2)/c q θ)=
      (q^2*Real.sqrt (1+q^2))*(sin θ^2/c q θ) by intro;ring]
    rw [intervalIntegral.integral_const_mul]
  rw [E,←actual_I2_scaled Q,←ratio_short Q,(measured T Q t).2]
  field_simp [HT,Q.ne',pi_ne_zero] <;>ring
theorem exists_unique_branch {s:ℝ} (S:0<s):∃! q:ℝ,0<q∧spinCurve q=s:=by
  let b:=2*s+1
  have B:0<b:=by dsimp [b];linarith
  have U:s≤spinCurve b:=(show s≤b^2/2 by dsimp [b];nlinarith [sq_nonneg s]).trans (curve_lower b)
  obtain ⟨q,Q,E⟩:=intermediate_value_Icc B.le curve_cont.continuousOn
    (show s∈Icc (spinCurve 0) (spinCurve b) from ⟨by rw [curve_zero];exact S.le,U⟩)
  have QP:0<q:=by
    have QN:0≤q:=Q.1
    by_contra! N
    have Z:q=0:=le_antisymm N QN
    rw [Z,curve_zero] at E
    linarith
  refine ⟨q,⟨QP,E⟩,?_⟩
  intro v V
  exact curve_strict.injOn V.1.le QP.le (V.2.trans E.symm)
def branch (s:ℝ):ℝ:=if S:0<s then Classical.choose (exists_unique_branch S).exists else 0
theorem branch_read {s:ℝ} (S:0<s):0<branch s∧spinCurve (branch s)=s:=by
  rw [branch,dif_pos S]
  exact Classical.choose_spec (exists_unique_branch S).exists
theorem branch_bound {s:ℝ} (S:0<s):branch s≤Real.sqrt (2*s):=by
  obtain ⟨P,E⟩:=branch_read S
  have A:=curve_lower (branch s)
  rw [E] at A
  apply (sq_le_sq₀ P.le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  linarith
theorem fixed_spin_q {S:ℝ} (SP:0<S):Tendsto (fun T:ℝ=>branch (S/T)) atTop rightZero:=by
  apply tendsto_nhdsWithin_iff.mpr
  have H:Tendsto (fun T:ℝ=>S/T) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul S
  have U:Tendsto (fun T:ℝ=>Real.sqrt (2*(S/T))) atTop (𝓝 0):=by
    simpa using (H.const_mul 2).sqrt
  refine ⟨?_,?_⟩
  · apply squeeze_zero' _ _ U
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T P
      exact (branch_read (div_pos SP P)).1.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T P
      exact branch_bound (div_pos SP P)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T P
    exact (branch_read (div_pos SP P)).1
theorem fixed_spin_actual {S T:ℝ} (SP:0<S) (TP:0<T) (t:ℝ):
    spin T (branch (S/T)) t=S:=by
  obtain ⟨Q,E⟩:=branch_read (div_pos SP TP)
  rw [←actual_spin_curve TP.ne' Q t] at E
  exact mul_right_cancel₀ (inv_ne_zero TP.ne') (by simpa [div_eq_mul_inv] using E)
theorem fixed_spin_energy_squared {S:ℝ} (SP:0<S) (t:ℝ):
    Tendsto (fun T:ℝ=>energy T (branch (S/T)) t^2/T) atTop (𝓝 (2*S)):=by
  have H:=((classical_short_Regge (T:=1) one_pos t).1.comp (fixed_spin_q SP)).const_mul (2*S)
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T TP
  let q:=branch (S/T)
  have Q:0<q:=(branch_read (div_pos SP TP)).1
  have E:energy T q t=T*energy 1 q t:=by
    rw [(measured T Q t).1,(measured 1 Q t).1];ring
  have F:spin T q t=T*spin 1 q t:=by
    rw [(measured T Q t).2,(measured 1 Q t).2];ring
  have G:spin T q t=S:=fixed_spin_actual SP TP t
  rw [G] at F
  have N:spin 1 q t≠0:=by intro Z;rw [Z,mul_zero] at F;exact SP.ne' F
  change 2*S*(energy 1 q t^2/(2*spin 1 q t))=energy T q t^2/T
  rw [E,F]
  field_simp [TP.ne',N] <;>ring
end AdS5CFT4.Perturbative.GKP.Short
#print axioms AdS5CFT4.Perturbative.GKP.Short.exists_unique_branch
#print axioms AdS5CFT4.Perturbative.GKP.Short.fixed_spin_energy_squared
