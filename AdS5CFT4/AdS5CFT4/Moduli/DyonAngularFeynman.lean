import AdS5CFT4.Moduli.DyonAngularMix
/-! Actual Fubini integrability and exact measured two-source kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators
theorem mixed_L1 {d:ℝ}(dp:0<d):
    Integrable (Function.uncurry (mixed d)) (rayMeasure.prod volume):=by
  apply positive_fubini
  · unfold Function.uncurry mixed mixedDen rho;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    exact ae_of_all _ (fun x=>by unfold mixed mixedDen rho;positivity)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [actual_spatial_mix dp ht]
    exact mul_pos (by positivity) (ray_pos ht _ _)
  · have J:(fun t=>∫x:V,mixed d t x)=ᵐ[rayMeasure] fun t=>π^2/(2*d)*ray 1 1 t:=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using actual_spatial_mix dp ht
    rw [integral_congr_ae J,integral_const_mul,beta_ray (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ))]
    exact mul_pos (by positivity) (beta_pos (by norm_num) (by norm_num))

theorem pair_integral {d:ℝ}(dp:0<d):(∫x:V,pair d x)=4*π/d:=by
  have E:(fun t=>∫x:V,mixed d t x)=ᵐ[rayMeasure] fun t=>π^2/(2*d)*ray 1 1 t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using actual_spatial_mix dp ht
  have F:(fun x:V=>∫t,mixed d t x ∂rayMeasure)=ᵐ[volume] fun x=>pair d x*beta (3/2) (3/2):=by
    filter_upwards [volume.ae_ne (0:V),volume.ae_ne (axis d)] with x h0 hd using exact_pair_parameter dp x h0 hd
  have H:=integral_integral_swap (mixed_L1 dp)
  rw [integral_congr_ae E,integral_const_mul,beta_ray (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ)),
    integral_congr_ae F,integral_mul_const,beta3half] at H
  have b:beta 1 1=1:=by unfold beta;norm_num [Gamma_one,Gamma_two]
  rw [b,mul_one] at H
  apply (mul_right_cancel₀ (show π/8≠0 by positivity))
  rw [←H]
  ring

theorem pair_L1 {d:ℝ}(dp:0<d):Integrable (pair d):=by
  apply Integrable.of_integral_ne_zero
  rw [pair_integral dp]
  positivity

#print axioms pair_integral
#print axioms pair_L1
end AdS5CFT4.Moduli.DyonAngular
