import AdS5CFT4.Gauge.BulkSoundEFHorizonDet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-! A genuine endpoint estimate for an already existing physical
metric profile on a punctured regular band. A short band with
bounded affine ODE coefficients prevents even a coordinate-independent
blowup. The proof uses a maximum on finite interior intervals and
the real mean-value bound, not a formal asymptotic expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Filter Set Metric
open scoped Topology

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

theorem short_band_uniform_bound {a b K B:ℝ}(ab:a<b)(kp:0≤K)(bp:0≤B)
    (short:(b-a)*K≤1/2) {H:ℝ→E}
    (diff:∀r∈Ioc a b,DifferentiableAt ℝ H r)
    (bound:∀r∈Ioc a b,‖deriv H r‖≤K*‖H r‖+B):
    ∀r∈Ioc a b,‖H r‖≤2*(‖H b‖+(b-a)*B):=by
  intro r hr
  have inS:Icc r b⊆Ioc a b:=fun x hx=>⟨hr.1.trans_le hx.1,hx.2⟩
  have C:ContinuousOn (fun x=>‖H x‖) (Icc r b):=
    continuous_norm.comp_continuousOn (fun x hx=>(diff x (inS hx)).continuousAt.continuousWithinAt)
  obtain ⟨m,hm,maxm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.2) C
  have D:‖H m-H b‖≤(K*‖H m‖+B)*‖m-b‖:=by
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx=>diff x (inS hx)) (fun x hx=> (bound x (inS hx)).trans
        (by linarith [mul_le_mul_of_nonneg_left (maxm hx) kp]))
      (convex_Icc r b) (right_mem_Icc.mpr hr.2) hm
  have P:‖m-b‖≤b-a:=by
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hm.2)]
    linarith [hr.1,hm.1]
  have E:=D.trans (mul_le_mul_of_nonneg_left P (by positivity))
  have Q:‖H m‖≤‖H m-H b‖+‖H b‖:=by
    simpa only [sub_add_cancel] using norm_add_le (H m-H b) (H b)
  have KQ:(b-a)*K*‖H m‖≤‖H m‖/2:=by
    nlinarith [mul_le_mul_of_nonneg_right short (norm_nonneg (H m))]
  have M:‖H m‖≤2*(‖H b‖+(b-a)*B):=by
    nlinarith only [Q,E,KQ]
  exact (maxm (left_mem_Icc.mpr hr.2)).trans M

theorem short_band_continuous_limit {a b K B:ℝ}(ab:a<b)(kp:0≤K)(bp:0≤B)
    (short:(b-a)*K≤1/2) {H:ℝ→E}
    (diff:∀r∈Ioc a b,DifferentiableAt ℝ H r)
    (bound:∀r∈Ioc a b,‖deriv H r‖≤K*‖H r‖+B):
    ∃ v:E,Tendsto H (𝓝[>] a) (𝓝 v):=by
  let C:=K*(2*(‖H b‖+(b-a)*B))+B
  have cp:0≤C:=by dsimp [C];positivity
  have D:∀r∈Ioc a b,‖deriv H r‖≤C:=fun r hr=>(bound r hr).trans
    (by dsimp [C];linarith [mul_le_mul_of_nonneg_left (short_band_uniform_bound ab kp bp short diff bound r hr) kp])
  have L(x y:ℝ)(hx:x∈Ioc a b)(hy:y∈Ioc a b):dist (H x) (H y)≤C*dist x y:=by
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le diff D (convex_Ioc a b) hy hx
  have G:Cauchy (map H (𝓝[>] a)):=by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,?_⟩
    intro ε ep
    let δ:=min (b-a) (ε/(2*(C+1)))
    have dp:0<δ:=lt_min (sub_pos.mpr ab) (by positivity)
    have ds:δ≤b-a:=min_le_left _ _
    have de:δ≤ε/(2*(C+1)):=min_le_right _ _
    refine ⟨H '' Ioc a (a+δ),?_,?_⟩
    · change H ⁻¹' (H '' Ioc a (a+δ))∈𝓝[>] a
      exact mem_of_superset (Ioc_mem_nhdsGT (by linarith)) (subset_preimage_image H _)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have hx':x∈Ioc a b:=⟨hx.1,by linarith [hx.2]⟩
      have hy':y∈Ioc a b:=⟨hy.1,by linarith [hy.2]⟩
      apply (L x y hx' hy').trans_lt
      have dis:dist x y≤δ:=by rw [Real.dist_eq,abs_le];constructor <;>linarith [hx.1,hx.2,hy.1,hy.2]
      have K:C*δ≤C*(ε/(2*(C+1))):=mul_le_mul_of_nonneg_left de cp
      have S:C*(ε/(2*(C+1)))<ε:=by
        rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg cp ep.le]
      exact ((mul_le_mul_of_nonneg_left dis cp).trans K).trans_lt S
  exact cauchy_iff_exists_le_nhds.mp G

#print axioms short_band_uniform_bound
#print axioms short_band_continuous_limit
end AdS5CFT4.Gauge.BulkSound.EF
