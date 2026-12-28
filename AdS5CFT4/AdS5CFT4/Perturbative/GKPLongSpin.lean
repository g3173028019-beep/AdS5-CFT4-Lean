import AdS5CFT4.Perturbative.GKPLongBounds
import AdS5CFT4.Perturbative.SL2TraceJets

/-! # Large-spin logarithm on both independent sides

The actual normalized classical folded string has S/q²→2√λ/π,
and (E−S)/log S→√λ/π. The actual noncompact one-loop gauge kernel
on even-spin twist-two scalar primaries instead gives
γ/log S→λ/(2π²). This proves the common logarithmic *shape* and both
regime-specific coefficients; no equality between those coefficients,
all-loop interpolation or quantum string correction is postulated.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Filter Set
open scoped Topology

theorem radial_log_bounds {q : ℝ} (Q : 1≤q) :
    log q≤I0 q ∧ I0 q≤log q+(log (π+1)+π/2) := by
  have h:0<q:=by linarith
  let X:=q*(π/2)
  have x : q≤X :=by dsimp [X];nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) h.le,h.le]
  have r:=root_le (h.le.trans x)
  obtain ⟨lo,hi⟩:=radial_integrals h
  change log (X+root X)≤I0 q at lo
  change I0 q≤ log (X+root X)+π/2 at hi
  have p : 0<X+root X:=by linarith [root_pos X]
  refine ⟨(Real.log_le_log h (by linarith [root_pos X])).trans lo,?_⟩
  have b : X+root X≤q*(π+1) :=by dsimp [X] at *;nlinarith
  have e:=Real.log_le_log p b
  rw [Real.log_mul h.ne' (by positivity)] at e
  linarith

theorem I0_limit : Tendsto (fun q : ℝ=>I0 q/log q) atTop (𝓝 1) := by
  let C:=log (π+1)+π/2
  have up:= (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C)
  simp only [mul_zero,add_zero] at up
  apply tendsto_const_nhds.squeeze' up
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
    exact (one_le_div (Real.log_pos hq)).2 (radial_log_bounds hq.le).1
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
    dsimp only [Function.comp_def]
    have g:= (radial_log_bounds hq.le).2
    rw [div_le_iff₀ (Real.log_pos hq)]
    field_simp [(Real.log_pos hq).ne'];dsimp [C];linarith

theorem I2_limit : Tendsto (fun q : ℝ=>I2 q/q^2) atTop (𝓝 1) := by
  have lo:=(tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (π/2))
  simp only [mul_zero,sub_zero] at lo
  apply lo.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
    convert (spin_integral_bound Q).1 using 1;ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
    exact (spin_integral_bound Q).2

theorem omega_ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)).sqrt
  change Tendsto (fun x : ℝ=>ratio x) _ _
  simpa [ratio,one_div,inv_pow] using h

theorem spin_scale {T : ℝ} (t : ℝ) : Tendsto (fun q=>spin T q t/q^2) atTop (𝓝 (2*T/π)) := by
  have h:= (omega_ratio_limit.mul I2_limit).const_mul (2*T/π)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
  rw [(measured T Q t).2];ring

theorem energy_minus (T t : ℝ) : Tendsto (fun q=>(energy T q t-spin T q t)/log q)
    atTop (𝓝 (2*T/π)) := by
  have invR := ((omega_ratio_limit.add (tendsto_const_nhds (x:=(1:ℝ)))).inv₀ (by norm_num))
  have C:=((I2_limit.mul invR).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop))
  have H:=(I0_limit.sub C).const_mul (2*T/π)
  simp only [mul_zero,sub_zero,mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  have Q : 0<q:=lt_trans zero_lt_one hq
  obtain ⟨e,s⟩:=measured T Q t
  have qs : ((ratio q)-1)*((ratio q)+1)=1/q^2 :=by linear_combination ratio_sq q
  have b : (ratio q)+1≠0:=by unfold ratio;positivity
  rw [e,s]
  dsimp only [Function.comp_def]
  field_simp [b,Q.ne',(Real.log_pos hq).ne',Real.pi_ne_zero] at qs ⊢
  linear_combination (norm:=ring) T*I2 q*qs

theorem log_spin_scale {T : ℝ} (ht : 0<T) (t : ℝ) :
    Tendsto (fun q=>log (spin T q t)/log q) atTop (𝓝 2) := by
  have pos : 0<2*T/π :=by positivity
  have H:=spin_scale (T:=T) t
  have F:=((Real.continuousAt_log pos.ne').tendsto.comp H).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have G:=(tendsto_const_nhds (x:=(2:ℝ))).add F
  simp only [mul_zero,add_zero] at G
  apply G.congr'
  filter_upwards [H.eventually_const_lt pos,eventually_gt_atTop (1:ℝ)] with q h hq
  have Q : 0<q:=lt_trans zero_lt_one hq
  have s : 0<spin T q t:= (div_pos_iff_of_pos_right (sq_pos_of_pos Q)).1 h
  dsimp only [Function.comp_def]
  rw [Real.log_div s.ne' (pow_ne_zero _ Q.ne'),Real.log_pow]
  field_simp [(Real.log_pos hq).ne'];ring

theorem folded_cusp {T : ℝ} (ht : 0<T) (t : ℝ) :
    Tendsto (fun q=>(energy T q t-spin T q t)/log (spin T q t)) atTop (𝓝 (T/π)) := by
  have H:=(energy_minus T t).div (log_spin_scale ht t) (by norm_num)
  rw [show (2*T/π)/2=T/π by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (Real.log_pos hq).ne' _ _

theorem two_regimes {lam : ℝ} (hl : 0<lam) (t : ℝ) :
    Tendsto (fun m : ℕ=>SL2.oneLoop lam (2*m)/log (2*(m:ℝ))) atTop (𝓝 (lam/(2*π^2))) ∧
    Tendsto (fun q=>(energy (Real.sqrt lam) q t-spin (Real.sqrt lam) q t)/log (spin (Real.sqrt lam) q t))
      atTop (𝓝 (Real.sqrt lam/π)) :=
  ⟨SL2.physical_ratio lam,folded_cusp (Real.sqrt_pos.2 hl) t⟩

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.spin_scale
#print axioms AdS5CFT4.Perturbative.GKP.two_regimes
