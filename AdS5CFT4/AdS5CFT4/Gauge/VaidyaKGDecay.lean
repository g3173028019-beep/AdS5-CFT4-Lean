import AdS5CFT4.Gauge.VaidyaKGJump
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The true normalizable falloff sufficient for zero shell jump:
any power bound Δ>3/2 on both state traces (or their difference)
excludes the r^{-3/2} homogeneous jump. No boundary solution
existence or full holographic Green function is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Filter Set
open scoped Topology
theorem normalizable_decay {J:ℝ→ℝ}{Δ C:ℝ}(hΔ:3/2<Δ)(C0:0≤C)
    (B:∀ᶠr:ℝ in atTop,‖J r‖≤C/r^Δ):
    Tendsto (weightedJump J) atTop (𝓝 0):=by
  have E:Tendsto (fun r:ℝ=>C*r^(-(Δ-3/2))) atTop (𝓝 0):=by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hΔ)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ E
  filter_upwards [B,eventually_gt_atTop (0:ℝ)] with r hr rp
  unfold weightedJump
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg rp.le (sqrt_nonneg _))]
  calc _≤(r*sqrt r)*(C/r^Δ):=mul_le_mul_of_nonneg_left hr (by positivity)
       _=C*r^(-(Δ-3/2)):=by
         have W:r*sqrt r=r^(3/2:ℝ):=by
           calc _=r^(1:ℝ)*r^(1/2:ℝ):=by rw [Real.rpow_one,Real.sqrt_eq_rpow]
                _=_:=by rw [←Real.rpow_add rp];norm_num
         rw [W]
         calc _=C*(r^(3/2:ℝ)*r^(-Δ)):=by rw [Real.rpow_neg rp.le];ring
              _=_:=by rw [←Real.rpow_add rp];congr 2;ring
theorem trace_power_jump {plus minus:ℝ→ℝ}{Δ C₁ C₂:ℝ}(hΔ:3/2<Δ)(h1:0≤C₁)(h2:0≤C₂)
    (P:∀ᶠr:ℝ in atTop,‖plus r‖≤C₁/r^Δ)
    (M:∀ᶠr:ℝ in atTop,‖minus r‖≤C₂/r^Δ):
    Tendsto (weightedJump (fun r=>plus r-minus r)) atTop (𝓝 0):=by
  apply normalizable_decay hΔ (add_nonneg h1 h2)
  filter_upwards [P,M] with r pr mr
  exact (norm_sub_le _ _).trans ((add_le_add pr mr).trans_eq (by ring))
#print axioms normalizable_decay
#print axioms trace_power_jump
end AdS5CFT4.Gauge.VaidyaKG
