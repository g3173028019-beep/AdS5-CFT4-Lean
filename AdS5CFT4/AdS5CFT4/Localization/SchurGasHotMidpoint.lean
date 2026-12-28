import AdS5CFT4.Localization.SchurGasHotProfile
/-! # Exact midpoint error for the Schur trace -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
theorem midpoint_bounds{h:ℝ}(H:0<h):
    |(∑'n:ℕ,hotProfile (h*((n:ℝ)+1/2)))-π/(2*h)|≤1:=by
  let f:ℝ→ℝ:=fun x↦hotProfile (h*x)
  have A:AntitoneOn f (Ici 0):=by
    intro x X y Y Z
    exact hot_anti (mem_Ici.mpr (mul_nonneg H.le X)) (mem_Ici.mpr (mul_nonneg H.le Y)) (mul_le_mul_of_nonneg_left Z H.le)
  have I:=profile_scaled_integrable H
  have S:Summable (fun n:ℕ↦f n):=by simpa [f] using profile_grid_sum H (show (0:ℝ)≤0 by norm_num)
  have T:Summable (fun n:ℕ↦f ((n:ℝ)+1/2)):=by simpa [f,add_comm] using profile_grid_sum H (show (0:ℝ)≤1/2 by norm_num)
  have U:Summable (fun n:ℕ↦f ((n:ℝ)+1)):=by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr S
  have L:(∑'n:ℕ,f ((n:ℝ)+1))≤∫x in Ioi (0:ℝ),f x:=by
    simpa only [Nat.cast_add,Nat.cast_one] using A.tsum_add_one_le_integral I (fun x _↦(hot_pos (h*x)).le)
  have R:(∫x in Ioi (0:ℝ),f x)≤∑'n:ℕ,f n:=A.integral_le_tsum S (fun x _↦(hot_pos (h*x)).le)
  have C:(∑'n:ℕ,f n)=1+∑'n:ℕ,f ((n:ℝ)+1):=by
    simpa [f,hot_zero,Nat.cast_add] using S.tsum_eq_zero_add
  have M:(∑'n:ℕ,f ((n:ℝ)+1))≤∑'n:ℕ,f ((n:ℝ)+1/2):=by
    apply U.tsum_le_tsum _ T
    intro n
    exact A (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1/2)) (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1)) (by linarith)
  have K:(∑'n:ℕ,f ((n:ℝ)+1/2))≤∑'n:ℕ,f n:=by
    apply T.tsum_le_tsum _ S
    intro n
    exact A (mem_Ici.mpr (Nat.cast_nonneg n)) (mem_Ici.mpr (by positivity : 0≤(n:ℝ)+1/2)) (by linarith)
  have E:(∫x in Ioi (0:ℝ),f x)=π/(2*h):=profile_scaled_integral H
  rw [←E,abs_le]
  change -(1:ℝ)≤(∑'n:ℕ,f ((n:ℝ)+1/2))-(∫x in Ioi (0:ℝ),f x) ∧ (∑'n:ℕ,f ((n:ℝ)+1/2))-(∫x in Ioi (0:ℝ),f x)≤1
  constructor <;> linarith only [L,R,C,M,K]
theorem actual_hot_trace_error{b:ℝ}(B:0<b):
    |b*total (exp (-b))-π/4|≤b:=by
  rw [total_midpoint B]
  have E:=midpoint_bounds (show 0<2*b by positivity)
  have J:b*(π/(2*(2*b)))=π/4:=by field_simp [B.ne'];ring
  rw [←J,←mul_sub,abs_mul,abs_of_pos B,mul_comm b]
  simpa using mul_le_mul_of_nonneg_right E B.le
theorem actual_hot_trace:
    Tendsto (fun b:ℝ↦b*total (exp (-b))) (𝓝[>] 0) (𝓝 (π/4)):=by
  have H:Tendsto (fun b:ℝ↦b) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _↦dist_nonneg)) _ H
  filter_upwards [self_mem_nhdsWithin] with b B
  rw [Real.dist_eq]
  exact actual_hot_trace_error B
#print axioms profile_integral
#print axioms total_midpoint
#print axioms actual_hot_trace_error
#print axioms actual_hot_trace
end AdS5CFT4.Localization.SchurGas
