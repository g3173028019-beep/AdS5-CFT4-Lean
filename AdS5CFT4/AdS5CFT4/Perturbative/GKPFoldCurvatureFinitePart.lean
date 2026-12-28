import AdS5CFT4.Perturbative.GKPFoldCurvatureCutoff

/-! The actual ordinary cutoff curvature integral on one half-period
diverges as 4/ε, while this symmetric Hadamard subtraction has zero
finite part. The source explicitly mentions a fold regularization;
this addresses its mathematical domain, not a paper falsification. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def foldResidualNum(p:Modulus)(x:ℝ):ℝ:=x*accel p x-radialVelocity p x

theorem fold_residual_jet(p:Modulus)(x:ℝ):HasDerivAt (foldResidualNum p)
    (x*((2*radialVelocity p x^2-foldSum p)*radialVelocity p x)) x:=by
  convert (((hasDerivAt_id x).mul (accel_jet p x)).sub (W_jet p x)) using 1
  · rfl
  · simp

theorem fold_residual_num_limit(p:Modulus):
    Tendsto (fun x:ℝ=>foldResidualNum p x/x^2) (𝓝[>] 0) (𝓝 0):=by
  have A:Tendsto (radialVelocity p) (𝓝[>] 0) (𝓝 (radialVelocity p 0)):=
    (W_jet p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [W_at_fold] at A
  have N:Tendsto (foldResidualNum p) (𝓝[>] 0) (𝓝 (foldResidualNum p 0)):=
    (fold_residual_jet p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E:foldResidualNum p 0=0:=by simp [foldResidualNum,W_at_fold]
  rw [E] at N
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Z:Tendsto (fun x:ℝ=>x^2) (𝓝[>] 0) (𝓝 0):=by simpa using X.pow 2
  have H:Tendsto (fun x:ℝ=>((2*radialVelocity p x^2-foldSum p)*radialVelocity p x)/2)
      (𝓝[>] 0) (𝓝 (((2*(0:ℝ)^2-foldSum p)*0)/2)):=
    (((((A.pow 2).const_mul 2).sub tendsto_const_nhds).mul A).div_const 2)
  simp only [mul_zero,zero_div] at H
  have C:Tendsto (fun x:ℝ=>x*((2*radialVelocity p x^2-foldSum p)*radialVelocity p x)/(2*x))
      (𝓝[>] 0) (𝓝 0):=by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x X
    field_simp [(show 0<x from X).ne']
  have J(x:ℝ):HasDerivAt (fun x:ℝ=>x^2) (2*x) x:=by
    convert ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · norm_num
  exact HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun x _=>fold_residual_jet p x) (fun x _=>J x) (fun x X=>by positivity [X.1])
    N Z C

theorem actual_fold_q_finite_part(p:Modulus):
    Tendsto (fun x:ℝ=>foldQ p x-1/x) (𝓝[>] 0) (𝓝 0):=by
  have H: Tendsto (fun x:ℝ=>(foldResidualNum p x/x^2)/(radialVelocity p x/x))
      (𝓝[>] 0) (𝓝 (0/(-foldScale p))):=
    (fold_residual_num_limit p).div (W_slope_fold p) (neg_ne_zero.mpr (foldScale_pos p).ne')
  rw [zero_div] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with x X
  have W:=actual_fold_W_nonzero p x X
  unfold foldResidualNum foldQ
  field_simp [W,X.1.ne']
  <;>ring

theorem actual_cutoff_leading(p:Modulus):
    Tendsto (fun ε:ℝ=>ε*(∫x in ε..π-ε,foldCurvatureDensity p x)) (𝓝[>] 0) (𝓝 4):=by
  have H:Tendsto (fun ε:ℝ=>4*(ε*foldQ p ε)) (𝓝[>] 0) (𝓝 (4*1)) :=
    (fold_quotient_limit p).const_mul 4
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<π/2 by positivity [pi_pos])] with ε E
  rw [actual_curvature_cutoff p E.1 E.2]
  ring

theorem actual_cutoff_finite_part(p:Modulus):
    Tendsto (fun ε:ℝ=>(∫x in ε..π-ε,foldCurvatureDensity p x)-4/ε) (𝓝[>] 0) (𝓝 0):=by
  have H:= (actual_fold_q_finite_part p).const_mul 4
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<π/2 by positivity [pi_pos])] with ε E
  rw [actual_curvature_cutoff p E.1 E.2]
  ring

theorem actual_cutoff_diverges(p:Modulus):
    Tendsto (fun ε:ℝ=>∫x in ε..π-ε,foldCurvatureDensity p x) (𝓝[>] 0) atTop:=by
  have H:=actual_cutoff_leading p
  have L:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),2<ε*(∫x in ε..π-ε,foldCurvatureDensity p x):=
    H.eventually (Ioi_mem_nhds (by norm_num: (2:ℝ)<4))
  have T:Tendsto (fun ε:ℝ=>2/ε) (𝓝[>] 0) atTop:=by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<2))
  apply tendsto_atTop_mono' (𝓝[>] (0:ℝ)) ?_ T
  filter_upwards [L,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε R E
  exact (div_le_iff₀ E).mpr (by linarith)

#print axioms actual_fold_q_finite_part
#print axioms actual_cutoff_finite_part
#print axioms actual_cutoff_diverges
end AdS5CFT4.Perturbative.GKP.Lame
