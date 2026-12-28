import AdS5CFT4.Localization.WindingSaddleTail
import Mathlib.Analysis.SpecialFunctions.Exp
/-! # Actual moving complex saddle: two Taylor orders with a controlled remainder
The formula is evaluated along the moving scale t/L, for each signed real t,
including t=0. No asymptotic differentiation is used. -/
noncomputable section
open Real Filter Finset
open Complex (I)
open scoped Topology
namespace AdS5CFT4.Localization.HighWinding
def oscDelta (t : ℝ) : ℂ := Complex.exp (I*(t:ℂ))-1
theorem exp_quadratic_bound {w : ℂ} (H : ‖w‖≤1) :
    ‖Complex.exp w-1-w-w^2/2‖≤‖w‖^3 := by
  have E := Complex.exp_bound (n:=3) H (by decide)
  norm_num [Finset.sum_range_succ] at E
  have F : Complex.exp w-1-w-w^2/2=Complex.exp w-(1+w+w^2/2) := by ring
  rw [F]
  exact E.trans (by nlinarith [pow_nonneg (norm_nonneg w) 3])
private theorem small_arg (t : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0<L ∧ ‖I*((t/L:ℝ):ℂ)‖≤1 := by
  filter_upwards [eventually_gt_atTop (|t|+1)] with L H
  have L0 : 0<L := by linarith [abs_nonneg t]
  refine ⟨L0,?_⟩
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos L0]
  exact (div_le_one L0).2 (by linarith)
theorem scaled_osc_first (t : ℝ) :
    Tendsto (fun L : ℝ ↦ (L:ℂ)*oscDelta (t/L)) atTop (𝓝 (I*(t:ℂ))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have B : Tendsto (fun L : ℝ ↦ |t|^2/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [small_arg t] with L hL
    obtain ⟨P,H⟩ := hL
    have P' : (L:ℂ)≠0 := by exact_mod_cast P.ne'
    have E : (L:ℂ)*oscDelta (t/L)-I*(t:ℂ) =
      (L:ℂ)*(Complex.exp (I*((t/L:ℝ):ℂ))-1-I*((t/L:ℝ):ℂ)) := by
      unfold oscDelta;push_cast;field_simp [P'] 
    rw [E,norm_mul,Complex.norm_real,Real.norm_of_nonneg P.le]
    calc _ ≤ L*‖I*((t/L:ℝ):ℂ)‖^2 :=
            mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le H) P.le
      _ = _ := by
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos P,div_pow]
        field_simp [P.ne']
theorem scaled_osc_second (t : ℝ) :
    Tendsto (fun L : ℝ ↦ (L:ℂ)^2*(oscDelta (t/L)-I*((t/L:ℝ):ℂ))) atTop
      (𝓝 (-((t:ℂ)^2)/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have B : Tendsto (fun L : ℝ ↦ |t|^3/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [small_arg t] with L hL
    obtain ⟨P,H⟩ := hL
    have P' : (L:ℂ)≠0 := by exact_mod_cast P.ne'
    have E : (L:ℂ)^2*(oscDelta (t/L)-I*((t/L:ℝ):ℂ))-(-((t:ℂ)^2)/2) =
      (L:ℂ)^2*(Complex.exp (I*((t/L:ℝ):ℂ))-1-I*((t/L:ℝ):ℂ)-(I*((t/L:ℝ):ℂ))^2/2) := by
      unfold oscDelta;push_cast;rw [mul_pow,Complex.I_sq];field_simp [P'] 
    rw [E,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg P.le]
    calc _≤L^2*‖I*((t/L:ℝ):ℂ)‖^3 := mul_le_mul_of_nonneg_left (exp_quadratic_bound H) (by positivity)
      _=_:=by
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos P,div_pow]
        field_simp [P.ne']
theorem phase_split_local {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    windingPhase r t=oscDelta t-I*(t:ℂ)+(r:ℂ)*(oscDelta t)^2/(1-circleZ r t) := by
  have D := den_ne hr hr' t
  unfold windingPhase oscDelta circleZ at *
  field_simp [D]
  ring
theorem local_saddle {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    Tendsto (fun L : ℝ ↦ (L:ℂ)^2*windingPhase r (t/L)) atTop
      (𝓝 ((-windingVar r/2*t^2:ℝ):ℂ)) := by
  have A := scaled_osc_second t
  have B := (scaled_osc_first t).pow 2
  have T : Tendsto (fun L : ℝ ↦ t/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have D : Tendsto (fun L : ℝ ↦ 1-circleZ r (t/L)) atTop (𝓝 (1-(r:ℂ))) := by
    have Z := (circleZ_cont r).continuousAt.tendsto.comp T
    simpa [Function.comp_def,circleZ] using tendsto_const_nhds.sub Z
  have R : (1-(r:ℂ))≠0 := by exact_mod_cast (show (1-r:ℝ)≠0 by linarith)
  have H := A.add ((B.const_mul (r:ℂ)).div D R)
  have E : -((t:ℂ)^2)/2+(r:ℂ)*(I*(t:ℂ))^2/(1-(r:ℂ))=
      ((-windingVar r/2*t^2:ℝ):ℂ) := by
    unfold windingVar;push_cast;rw [mul_pow,Complex.I_sq];field_simp [R];ring
  rw [E] at H
  apply H.congr'
  filter_upwards [] with L
  rw [phase_split_local hr hr']
  simp only [Pi.div_apply]
  ring
#print axioms local_saddle
end AdS5CFT4.Localization.HighWinding
