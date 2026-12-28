import AdS5CFT4.Localization.InstantonChiRadial
/-! # Uniform concentration of the rank-dependent radial law
The estimate controls the actual probability mass off the limiting
sphere. It is not merely a stationary-point equation. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonShell
open InstantonChiRadial
def scaled (n:ℕ) (ρ r:ℝ):=ρ*r/√(N n)
def event (n:ℕ) (ρ ε r:ℝ):ℝ:=if ε≤|scaled n ρ r-1| then 1 else 0
theorem norm_sq (n:ℕ) (ρ r:ℝ) : scaled n ρ r^2=Y n ρ r := by
  unfold scaled Y;rw [div_pow,sq_sqrt (by unfold N;positivity),mul_pow]
private theorem wpos (n:ℕ) (ρ:ℝ) {r:ℝ} (h:0<r) : 0<w n ρ r := by unfold w;positivity
theorem mle {ρ:ℝ} (h:0<ρ) (n:ℕ) : IntegrableOn (fun r↦(Y n ρ r-1)^2*w n ρ r) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero;intro E
  have P:=radius_mse h n;rw [expect,E,zero_div] at P
  exact (show 0 < 1/(2*N n) by unfold N;positivity).ne P
theorem tail {ρ ε:ℝ} (h:0<ρ) (e:0<ε) (n:ℕ) :
    0≤expect n ρ (event n ρ ε) ∧ expect n ρ (event n ρ ε)≤1/(2*N n*ε^2) := by
  have M: ∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),0≤event n ρ ε r*w n ρ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr;apply mul_nonneg _ (wpos n ρ hr).le;unfold event;split_ifs <;>norm_num
  have L: ∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),event n ρ ε r*w n ρ r≤ (1/ε^2)*((Y n ρ r-1)^2*w n ρ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ (wpos n ρ hr).le
    have s:0≤scaled n ρ r:=div_nonneg (mul_nonneg h.le hr.out.le) (sqrt_nonneg _)
    unfold event;split_ifs with t
    · have P:(scaled n ρ r-1)^2≤(Y n ρ r-1)^2 := by
        rw [←norm_sq,show scaled n ρ r^2-1=(scaled n ρ r-1)*(scaled n ρ r+1) by ring,mul_pow]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤(scaled n ρ r+1)^2 by nlinarith [sq_nonneg (scaled n ρ r)]) (sq_nonneg (scaled n ρ r-1))
      have Q:=sq_le_sq' (by linarith [abs_nonneg (scaled n ρ r-1)]) t
      rw [sq_abs] at Q;rw [one_div_mul_eq_div,le_div_iff₀ (sq_pos_of_pos e),one_mul]
      exact Q.trans P
    · positivity
  have C:=integral_mono_of_nonneg M ((mle h n).const_mul (1/ε^2)) L
  rw [integral_const_mul] at C
  refine ⟨div_nonneg (integral_nonneg_of_ae M) (pos h n 0).le,?_⟩
  calc expect n ρ (event n ρ ε) ≤ ((1/ε^2)*(∫r in Ioi 0,(Y n ρ r-1)^2*w n ρ r))/moment n 0 ρ :=
         div_le_div_of_nonneg_right C (pos h n 0).le
       _=1/ε^2*expect n ρ (fun r↦(Y n ρ r-1)^2) := by unfold expect;ring
       _=_ := by rw [radius_mse h];ring
theorem weak_shell {ρ ε:ℝ} (h:0<ρ) (e:0<ε):
    Tendsto (fun n:ℕ ↦expect n ρ (event n ρ ε)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n ↦(tail h e n).1) (fun n ↦(tail h e n).2)
  apply tendsto_const_nhds.div_atTop
  have t:Tendsto (fun n:ℕ ↦N n) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact (t.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_const (sq_pos_of_pos e)
#print axioms tail
#print axioms weak_shell
end AdS5CFT4.Localization.InstantonShell

