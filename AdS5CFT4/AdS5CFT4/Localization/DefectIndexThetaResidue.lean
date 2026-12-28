import AdS5CFT4.Localization.DefectIndexThetaLimit
/-! # The actual simple theta₀ zero underlying the defect contour residues
For fixed |q|<1 the infinite product is continuous in its second
argument by the same dominated-product theorem, and the nonzero
Pochhammer factor at z=q follows from true absolute summability
and nonvanishing of every factor. Separating the single zero at
holonomy u=0 then gives the literal complex derivative and inverse
pole coefficient in 2306.05463 G.11. This is a local residue coefficient,
not the full Jeffrey–Kirwan contour calculation.
-/
open Complex Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexTheta
theorem poch_continuous {q:ℂ}(Q:‖q‖ < 1):Continuous (poch q):=by
  apply continuous_iff_continuousAt.mpr
  intro z
  let f:ℂ→ℕ→ℂ:=fun w n ↦ -(w*q^n)
  let b:ℕ→ℝ:=fun n ↦(‖z‖+1)*‖q‖^n
  have S:Summable b:=(summable_geometric_of_lt_one (norm_nonneg q) Q).mul_left _
  have D:∀ᶠ w in 𝓝 z,∀n:ℕ,‖f w n‖ ≤ b n:=by
    have E:∀ᶠ w in 𝓝 z,‖w‖ < ‖z‖+1:=(continuous_norm.continuousAt (x:=z)).eventually (Iio_mem_nhds (lt_add_of_pos_right ‖z‖ zero_lt_one))
    filter_upwards [E] with w W n
    simp only [f,b,norm_neg,norm_mul,norm_pow]
    gcongr
  have P:∀n:ℕ,Tendsto (fun w ↦f w n) (𝓝 z) (𝓝 (f z n)):=by intro n;unfold f;exact ((continuous_id.mul continuous_const).neg.continuousAt (x:=z)).tendsto
  have T:=tendsto_tprod_one_add_of_dominated_convergence (g:=f z) (f:=f) S P D
  change Tendsto (poch q) (𝓝 z) (𝓝 (poch q z))
  exact T
theorem poch_nonzero {q:ℂ}(Q:‖q‖ < 1)(z:ℂ)(Z:∀n:ℕ,z*q^n≠1):
    poch q z≠0:=by
  unfold poch
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable (f:=fun n:ℕ ↦ -(z*q^n))
  · intro n J;apply Z n;linear_combination -J
  · simpa only [norm_neg] using summable_norm Q z
theorem poch_q_nonzero {q:ℂ}(Q:‖q‖ < 1):poch q q≠0:=by
  apply poch_nonzero Q
  intro n E
  have H:‖q*q^n‖ < 1:=by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) Q.le)).trans_lt Q
  rw [E,norm_one] at H
  exact (lt_irrefl 1 H)
theorem qmag {σ:ℂ}(H:0 < σ.im):‖exp2 σ‖ < 1:=by
  rw [exp2_norm,Real.exp_lt_one_iff];nlinarith [mul_pos Real.pi_pos H]
theorem exp2_zero:exp2 0=0+1:=by simp [exp2]
theorem exp2_D(z:ℂ):HasDerivAt exp2 (2*(Real.pi:ℂ)*Complex.I*exp2 z) z:=by
  unfold exp2
  convert (((hasDerivAt_id z).const_mul (2*(Real.pi:ℂ)*Complex.I)).cexp) using 1 <;>simp [id_eq] <;>ring
theorem actual_zero {σ:ℂ}(H:0 < σ.im):physical σ 0=0:=by
  unfold physical theta
  rw [exp2_zero,zero_add,split (qmag H)]
  simp
theorem actual_simple_zero {σ:ℂ}(H:0 < σ.im):
    HasDerivAt (physical σ) (-(2*(Real.pi:ℂ)*Complex.I)*(poch (exp2 σ) (exp2 σ))^2) 0:=by
  let q:=exp2 σ
  have Q:‖q‖ < 1:=qmag H
  have D:=((exp2_D 0).const_sub (1:ℂ)).tendsto_slope_zero
  have P: Tendsto (fun z:ℂ ↦z⁻¹*(1-exp2 z)) (𝓝[≠] 0) (𝓝 (-(2*(Real.pi:ℂ)*Complex.I))) :=by
    simpa only [exp2_zero,zero_add,mul_one,Pi.sub_apply,sub_self,sub_zero,smul_eq_mul] using D
  have C1:ContinuousAt (fun z:ℂ ↦poch q (exp2 z*q)) 0:=
    (poch_continuous Q).continuousAt.comp ((exp2_D 0).continuousAt.mul continuousAt_const)
  have C2:ContinuousAt (fun z:ℂ ↦poch q (q/exp2 z)) 0:=
    (poch_continuous Q).continuousAt.comp (continuousAt_const.div (exp2_D 0).continuousAt (exp2_ne _))
  have T:=P.mul ((C1.tendsto.mul C2.tendsto).mono_left nhdsWithin_le_nhds)
  simp only [exp2_zero,zero_add,one_mul,div_one] at T
  rw [hasDerivAt_iff_tendsto_slope_zero,actual_zero H]
  have R:-(2*(Real.pi:ℂ)*Complex.I)*(poch q q*poch q q)=
      -(2*(Real.pi:ℂ)*Complex.I)*(poch q q)^2:=by ring
  rw [R] at T
  apply T.congr';filter_upwards [] with z
  rw [zero_add,sub_zero,smul_eq_mul]
  unfold physical theta
  change _=z⁻¹*(poch q (exp2 z)*poch q (q/exp2 z))
  rw [split Q (exp2 z)]
  ring
theorem derivative_nonzero {σ:ℂ}(H:0 < σ.im):deriv (physical σ) 0≠0:=by
  rw [(actual_simple_zero H).deriv]
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) P) Complex.I_ne_zero))
    (pow_ne_zero _ (poch_q_nonzero (qmag H)))
#print axioms poch_nonzero
#print axioms actual_simple_zero
#print axioms derivative_nonzero
end AdS5CFT4.Localization.DefectIndexTheta
