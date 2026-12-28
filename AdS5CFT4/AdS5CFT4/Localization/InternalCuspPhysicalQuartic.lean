import AdS5CFT4.Localization.InternalCuspSmallAngleMeasured
/-! Eliminate the conserved world-sheet momentum ℓ from the actual
measured angle and energy. The small-angle coefficient is obtained
by a limit of the true original integrals, not a formal inverse series. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.InternalCusp

lemma near_small_right:∀ᶠ ℓ:ℝ in 𝓝[>] (0:ℝ),0 < ℓ ∧ ℓ ≤ 1/2:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/2))] with ℓ A B
  exact ⟨A,(mem_Iio.mp B).le⟩

lemma angle_cubic_limit:
    Tendsto (fun ℓ:ℝ=>(angle ℓ-π*ℓ)/ℓ^3) (𝓝[>] (0:ℝ)) (𝓝 (π/4)):=by
  have C:Tendsto (fun ℓ:ℝ=>π/4+3*π*ℓ^2) (𝓝[>] (0:ℝ)) (𝓝 (π/4)):=by
    have H:Continuous (fun ℓ:ℝ=>π/4+3*π*ℓ^2):=by fun_prop
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds C
  · filter_upwards [near_small_right] with ℓ H
    apply (le_div_iff₀ (pow_pos H.1 _)).2
    linarith only [(actual_angle_remainder ℓ H.1.le H.2).1]
  · filter_upwards [near_small_right] with ℓ H
    apply (div_le_iff₀ (pow_pos H.1 _)).2
    linarith only [(actual_angle_remainder ℓ H.1.le H.2).2]

lemma angle_ratio_limit:
    Tendsto (fun ℓ:ℝ=>angle ℓ/ℓ) (𝓝[>] (0:ℝ)) (𝓝 π):=by
  have C:Tendsto (fun ℓ:ℝ=>π+π*ℓ^2/4+3*π*ℓ^4) (𝓝[>] (0:ℝ)) (𝓝 π):=by
    have H:Continuous (fun ℓ:ℝ=>π+π*ℓ^2/4+3*π*ℓ^4):=by fun_prop
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds C
  · filter_upwards [near_small_right] with ℓ H
    apply (le_div_iff₀ H.1).2
    have J:0 ≤ π*ℓ^3/4:=div_nonneg (mul_nonneg pi_pos.le (pow_nonneg H.1.le _)) (by norm_num)
    linarith only [(actual_angle_remainder ℓ H.1.le H.2).1,J]
  · filter_upwards [near_small_right] with ℓ H
    apply (div_le_iff₀ H.1).2
    linarith only [(actual_angle_remainder ℓ H.1.le H.2).2]

lemma angle_tends_zero:Tendsto angle (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=angle_ratio_limit.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [near_small_right] with ℓ Hℓ
  change angle ℓ/ℓ*ℓ=angle ℓ
  exact div_mul_cancel₀ _ Hℓ.1.ne'

lemma angle_positive{ℓ:ℝ}(L:0 < ℓ)(U:ℓ ≤ 1/2):0 < angle ℓ:=by
  have A:0 < π*ℓ:=mul_pos pi_pos L
  have B:0 ≤ π*ℓ^3/4:=by positivity
  linarith only [A,B,(actual_angle_remainder ℓ L.le U).1]

lemma action_quartic_limit:
    Tendsto (fun ℓ:ℝ=>(reducedEnergy ℓ-π*ℓ^2/2)/ℓ^4) (𝓝[>] (0:ℝ)) (𝓝 (3*π/16)):=by
  have C:Tendsto (fun ℓ:ℝ=>3*π/16+5*π*ℓ^2) (𝓝[>] (0:ℝ)) (𝓝 (3*π/16)):=by
    have H:Continuous (fun ℓ:ℝ=>3*π/16+5*π*ℓ^2):=by fun_prop
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds C
  · filter_upwards [near_small_right] with ℓ H
    apply (le_div_iff₀ (pow_pos H.1 _)).2
    linarith only [(actual_action_remainder ℓ H.1.le H.2).1]
  · filter_upwards [near_small_right] with ℓ H
    apply (div_le_iff₀ (pow_pos H.1 _)).2
    linarith only [(actual_action_remainder ℓ H.1.le H.2).2]

theorem actual_quartic_angle:
    Tendsto (fun ℓ:ℝ=>(reducedEnergy ℓ-(angle ℓ)^2/(2*π))/(angle ℓ)^4)
      (𝓝[>] (0:ℝ)) (𝓝 (-1/(16*π^3))):=by
  -- Normalize the add-constant parameter explicitly.
  have B:Tendsto (fun ℓ:ℝ=>(angle ℓ/ℓ+π)/(2*π)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have H:=(angle_ratio_limit.add (show Tendsto (fun _:ℝ=>π) (𝓝[>] (0:ℝ)) (𝓝 π) from tendsto_const_nhds)).div_const (2*π)
    rw [show (π+π)/(2*π)=1 by field_simp [pi_ne_zero] <;> ring] at H
    exact H
  have E:=action_quartic_limit.sub (angle_cubic_limit.mul B)
  have J:3*π/16-(π/4)*1= -π/16:=by ring
  rw [J] at E
  have V:π^4≠0:=pow_ne_zero _ pi_ne_zero
  have W:=E.div (angle_ratio_limit.pow 4) V
  have Z:(-π/16)/(π^4)= -1/(16*π^3):=by field_simp [pi_ne_zero]
  rw [Z] at W
  apply W.congr'
  filter_upwards [near_small_right] with ℓ H
  change (((reducedEnergy ℓ-π*ℓ^2/2)/ℓ^4-((angle ℓ-π*ℓ)/ℓ^3)*((angle ℓ/ℓ+π)/(2*π)))/(angle ℓ/ℓ)^4)
      =(reducedEnergy ℓ-(angle ℓ)^2/(2*π))/(angle ℓ)^4
  field_simp [pi_ne_zero,H.1.ne',(angle_positive H.1 H.2).ne']
  ring

#print axioms angle_ratio_limit
#print axioms actual_quartic_angle
end AdS5CFT4.Localization.InternalCusp
