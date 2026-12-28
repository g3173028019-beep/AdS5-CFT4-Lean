import AdS5CFT4.Localization.BoundaryMatterWeak
import AdS5CFT4.Localization.BoundaryMatterDualWard
/-! True weak/strong ordered coupling limits of the normalized
hemisphere displacement data, from actual moving-width moments and
the independently derived dual integral. The two nonzero finite
coupling sectors trade their limiting decoupling roles. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

theorem moment_atTop(W:Weight)(k:ℕ):
    Tendsto (fun b:ℝ↦b^k*moment W b k) atTop (𝓝 (moment unitWeight 1 k)):=by
  have S:Tendsto (fun b:ℝ↦(sqrt b)⁻¹) atTop (𝓝[>] 0):=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_sqrt_atTop
  apply ((weak_moment_limit W k).comp S).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b B
  simp only [Function.comp_apply,inv_pow,sq_sqrt B.le,inv_inv]

theorem mean_atTop(W:Weight):
    Tendsto (fun b:ℝ↦b*mean W b) atTop (𝓝 (1/2)):=by
  have H:=moment_atTop W 1
  rw [unit_moment1] at H
  simpa [moment,mean,pow_one] using H
theorem var_atTop(W:Weight):
    Tendsto (fun b:ℝ↦b^2*variance W b) atTop (𝓝 (1/2)):=by
  have H:=moment_atTop W 2
  rw [unit_moment2] at H
  have J:=H.sub ((mean_atTop W).pow 2)
  norm_num at J
  apply J.congr'
  filter_upwards with b
  unfold variance moment
  ring

theorem β_atBot:Tendsto β atBot atTop:=by
  unfold β
  exact (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop (by positivity)
theorem F1_weak(W:Weight):Tendsto (deriv (F W)) atBot (𝓝 (-1/4)):=by
  rw [show deriv (F W)=F1 W from funext (actual_F1 W)]
  unfold F1
  have H:=((mean_atTop W).comp β_atBot).const_sub (1/4)
  norm_num at H
  simpa [neg_div] using H
theorem F2_weak(W:Weight):Tendsto (iteratedDeriv 2 (F W)) atBot (𝓝 0):=by
  rw [show iteratedDeriv 2 (F W)=F2 W from funext (actual_F2 W)]
  unfold F2
  have H:=((mean_atTop W).comp β_atBot).sub ((var_atTop W).comp β_atBot)
  simpa using H
theorem ratio_weak(W:Weight):Tendsto (ratioD W) atBot (𝓝 1):=by
  unfold ratioD
  simpa using ((F2_weak W).const_mul 4).const_sub 1
theorem weak_sectors(W:Weight):
    Tendsto (rhoPlus W) atBot (𝓝 4)∧Tendsto (rhoMinus W) atBot (𝓝 0):=by
  unfold rhoPlus rhoMinus
  have H:=((F2_weak W).const_sub (1/4))
  constructor
  · have T:=(H.sub (F1_weak W)).const_mul 8
    norm_num at T;exact T
  · have T:=(H.add (F1_weak W)).const_mul 8
    norm_num at T;exact T

theorem dualS_atTop:Tendsto dualS atTop atBot:=by
  unfold dualS
  exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot

theorem F1_strong{n:ℕ}(N:0<n):
    Tendsto (deriv (F (hyperWeight n))) atTop (𝓝 (1/4)):=by
  have H:=((F1_weak (dualWeight n N)).comp dualS_atTop).neg
  norm_num at H
  exact H.congr' (.of_forall fun s↦(F1_reflect N s).symm)
theorem F2_strong{n:ℕ}(N:0<n):
    Tendsto (iteratedDeriv 2 (F (hyperWeight n))) atTop (𝓝 0):=
  ((F2_weak (dualWeight n N)).comp dualS_atTop).congr' (.of_forall fun s↦(F2_reflect N s).symm)
theorem ratio_strong{n:ℕ}(N:0<n):Tendsto (ratioD (hyperWeight n)) atTop (𝓝 1):=by
  unfold ratioD
  simpa using ((F2_strong N).const_mul 4).const_sub 1
theorem strong_sectors{n:ℕ}(N:0<n):
    Tendsto (rhoPlus (hyperWeight n)) atTop (𝓝 0)∧Tendsto (rhoMinus (hyperWeight n)) atTop (𝓝 4):=by
  unfold rhoPlus rhoMinus
  have H:=((F2_strong N).const_sub (1/4))
  constructor
  · have T:=(H.sub (F1_strong N)).const_mul 8
    norm_num at T;exact T
  · have T:=(H.add (F1_strong N)).const_mul 8
    norm_num at T;exact T
#print axioms ratio_weak
#print axioms ratio_strong
#print axioms weak_sectors
#print axioms strong_sectors
end AdS5CFT4.Localization.BoundaryMatter
