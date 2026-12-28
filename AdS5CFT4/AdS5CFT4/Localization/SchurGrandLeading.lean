import AdS5CFT4.Localization.SchurGrandLargeRank
import AdS5CFT4.Localization.SchurGrandCanonical
/-! The genuine fixed-q first finite-rank correction to the
measured Schur index, with the all-orders remainder controlled.
The same grand theta identity input is used, not the D3
worldvolume interpretation of the n>0 terms. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGrand

def leading(q:ℝ)(N:ℕ):ℝ:=(N+2:ℝ)*q^(N+1)
theorem leading_pos{q:ℝ}(Q:0<q)(N:ℕ):0<leading q N:=by unfold leading;positivity
theorem small_le_leading{q:ℝ}(Q:0<q)(N:ℕ):small q N≤leading q N:=by
  unfold small leading
  gcongr
  linarith

theorem corrected_limit{u:ℝ}(U:0<u)(U1:u<1):
    Tendsto (fun N:ℕ=>(totalCorrection u N-1)/leading (u^4) N) atTop (𝓝 (-1)):=by
  have Q:0<u^4:=by positivity
  have Q1:u^4<1:=pow_lt_one₀ U.le U1 (by decide)
  have H:=small_limit Q Q1
  have B:Tendsto (fun N=>2*small (u^4) N/(1-small (u^4) N)) atTop (𝓝 0):=by
    have T: Tendsto ((fun x=>2*small (u^4) x)/(fun x=>1-small (u^4) x)) atTop (𝓝 0):=by
      simpa only [mul_zero,sub_zero,zero_div] using (H.const_mul 2).div (H.const_sub 1) (by norm_num)
    exact T
  have E:Tendsto (fun N=>((totalCorrection u N-1)+leading (u^4) N)/leading (u^4) N)
      atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ B
    filter_upwards [H.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop (0:ℕ)] with N S NN
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (leading_pos Q N)]
    have D:=actual_remainder_bound U U1 NN S
    change |totalCorrection u N-1+leading (u^4) N|≤_ at D
    apply (div_le_iff₀ (leading_pos Q N)).mpr
    apply D.trans
    have P:0 < 1-small (u^4) N:=sub_pos.mpr S
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ P.le
    rw [pow_two,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (small_le_leading Q N) (by unfold small;positivity)
  have F:=E.sub_const 1
  simp only [zero_sub] at F
  apply F.congr'
  filter_upwards with N
  field_simp [show leading (u^4) N≠0 from (leading_pos Q N).ne']
  <;>ring

theorem measured_first_correction{u:ℝ}(U:0<u)(U1:u<1)
    (Theta:∀x:ℝ,|x|≤1→thetaGrand u x=∑'n,grandCoeff (u^2) n*x^n):
    Tendsto (fun N:ℕ=>(theta4R (u^4)*measuredIndex u N-1)/leading (u^4) N) atTop (𝓝 (-1)):=by
  apply (corrected_limit U U1).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N NN
  rw [measured_all_orders U U1 NN Theta]
  rfl

#print axioms corrected_limit
#print axioms measured_first_correction
end AdS5CFT4.Localization.SchurGrand
