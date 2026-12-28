import AdS5CFT4.Perturbative.GKPShortBranch
/-! # Fixed classical spin, actual short-branch energy normalization.
For every fixed positive real spin S the unique classical folded branch
at tension T has E/√T→√(2S). Its first classical energy correction
√T(E−√(2TS))→(3/2)S²/[2√(2S)]. At S=2 the leading 2λ^(1/4)
and classical correction 3/2λ^(−1/4) do not determine quantum Konishi. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Short
open Real Filter Set
open scoped Topology Interval
theorem actual_energy_pos {T q:ℝ} (HT:0<T) (Q:0<q) (t:ℝ):0<energy T q t:=by
  rw [(measured T Q t).1]
  apply mul_pos (by positivity)
  have A:0<I0 q:=quarter_pos q Q
  have B:0≤I2 q:=by
    unfold I2 quarter
    apply intervalIntegral.integral_nonneg (by positivity)
    intro θ _
    positivity [c_pos q θ]
  linarith
theorem fixed_spin_leading {S:ℝ} (SP:0<S) (t:ℝ):
    Tendsto (fun T:ℝ=>energy T (branch (S/T)) t/Real.sqrt T) atTop (𝓝 (Real.sqrt (2*S))):=by
  have H:=(fixed_spin_energy_squared SP t).sqrt
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T TP
  have Q:0<branch (S/T):=(branch_read (div_pos SP TP)).1
  rw [Real.sqrt_div (sq_nonneg _) T,Real.sqrt_sq_eq_abs,abs_of_pos (actual_energy_pos TP Q t)]
theorem fixed_spin_curvature {S:ℝ} (SP:0<S) (t:ℝ):
    Tendsto (fun T:ℝ=>energy T (branch (S/T)) t^2-2*T*S) atTop (𝓝 (3/2*S^2)):=by
  have H:=((classical_short_Regge (T:=1) one_pos t).2.comp (fixed_spin_q SP)).const_mul (S^2)
  rw [mul_comm (S^2) (3/2:ℝ)] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T TP
  let q:=branch (S/T)
  have Q:0<q:=(branch_read (div_pos SP TP)).1
  have E:energy T q t=T*energy 1 q t:=by rw [(measured T Q t).1,(measured 1 Q t).1];ring
  have F:spin T q t=T*spin 1 q t:=by rw [(measured T Q t).2,(measured 1 Q t).2];ring
  have G:spin T q t=S:=fixed_spin_actual SP TP t
  rw [G] at F
  have N:spin 1 q t≠0:=by intro Z;rw [Z,mul_zero] at F;exact SP.ne' F
  change S^2*((energy 1 q t^2-2*1*spin 1 q t)/(spin 1 q t)^2)=energy T q t^2-2*T*S
  rw [E,F]
  field_simp [N] <;>ring
theorem fixed_spin_energy_correction {S:ℝ} (SP:0<S) (t:ℝ):
    Tendsto (fun T:ℝ=>Real.sqrt T*(energy T (branch (S/T)) t-Real.sqrt (2*T*S))) atTop
      (𝓝 ((3/2*S^2)/(2*Real.sqrt (2*S)))):=by
  have P:0<Real.sqrt (2*S):=by positivity
  have H:=(fixed_spin_curvature SP t).div ((fixed_spin_leading SP t).add_const (Real.sqrt (2*S))) (by positivity)
  rw [show Real.sqrt (2*S)+Real.sqrt (2*S)=2*Real.sqrt (2*S) by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T TP
  let q:=branch (S/T)
  let e:=energy T q t
  have Q:0<q:=(branch_read (div_pos SP TP)).1
  have E:0<e:=actual_energy_pos TP Q t
  have D:0<Real.sqrt T:=Real.sqrt_pos.2 TP
  have F:0<e+Real.sqrt T*Real.sqrt (2*S):=by positivity
  change (e^2-2*T*S)/(e/Real.sqrt T+Real.sqrt (2*S))=
    Real.sqrt T*(e-Real.sqrt (2*T*S))
  rw [show 2*T*S=T*(2*S) by ring,Real.sqrt_mul TP.le]
  have R:e^2-T*(2*S)=(e-Real.sqrt T*Real.sqrt (2*S))*(e+Real.sqrt T*Real.sqrt (2*S)):=by
    calc
      _=e^2-(Real.sqrt T)^2*(Real.sqrt (2*S))^2:=by rw [Real.sq_sqrt TP.le,Real.sq_sqrt (by positivity)]
      _=_:=by ring
  rw [R]
  have M:e/Real.sqrt T+Real.sqrt (2*S)=(e+Real.sqrt T*Real.sqrt (2*S))/Real.sqrt T:=by field_simp [D.ne']
  rw [M]
  field_simp [D.ne',F.ne'] <;>ring
theorem classical_S_two (t:ℝ):
    Tendsto (fun T:ℝ=>energy T (branch (2/T)) t/Real.sqrt T) atTop (𝓝 2)∧
    Tendsto (fun T:ℝ=>Real.sqrt T*(energy T (branch (2/T)) t-Real.sqrt (4*T))) atTop (𝓝 (3/2)):=by
  have E:=fixed_spin_leading (S:=2) (by norm_num) t
  have C:=fixed_spin_energy_correction (S:=2) (by norm_num) t
  norm_num at E C
  refine ⟨E,C.congr' (Eventually.of_forall fun T=>?_ )⟩
  have H:Real.sqrt 2*Real.sqrt T*Real.sqrt 2=Real.sqrt (4*T):=by
    rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
    calc _=(Real.sqrt 2)^2*Real.sqrt T:=by ring
         _=_:=by rw [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  rw [H]
end AdS5CFT4.Perturbative.GKP.Short
#print axioms AdS5CFT4.Perturbative.GKP.Short.classical_S_two
