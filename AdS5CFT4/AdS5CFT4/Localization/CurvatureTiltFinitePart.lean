import AdS5CFT4.Localization.CurvatureTiltFinitePartLimit
/-! The unique finite angular part of the original source
kernel. Its logarithm is the actual ordered u=0 Dirichlet
constant, and the origin is fixed by the actual unshifted
Euler Gamma derivative. The difference follows from Abel
regulation before taking the angular limit. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel
open AdS5CFT4.Localization.CurvatureContour (gammaKernel)
open AdS5CFT4.Localization.CurvatureGammaPhase (gammaKernel_exact regular regularTerm)
def originalK(φ u:ℝ):ℂ:=Complex.exp ((2*φ*u:ℝ):ℂ)*rationalKernel φ u
def regularK(u:ℝ):ℂ:=gammaKernel u+2*I*(Real.eulerMascheroniConstant:ℂ)

theorem actual_origin_value(u:ℝ):(∑'n:ℕ,originDiff u n)=regularK u:=by
  unfold regularK
  rw [gammaKernel_exact]
  unfold regular
  simp_rw [originDiff,origin_term]
  rw [Complex.ofReal_tsum,←tsum_mul_left]
  have E:(∑'n:ℕ,2*I*(u:ℂ)^2/((p n:ℂ)*((p n:ℂ)^2+(u:ℂ)^2)))=
      ∑'n:ℕ,2*I*(u:ℂ)^2*(regularTerm n u:ℂ):=by
    apply tsum_congr
    intro n
    unfold regularTerm CurvatureGammaPhase.p p
    push_cast
    ring
  rw [E]
  ring

lemma original_zero(φ:ℝ):originalK φ 0=constant φ:=by
  unfold originalK rationalKernel
  simp

theorem actual_finite_part(u φ:ℝ)(P:0<φ)(P1:φ≤π/2)(U:2*φ * |u|≤1):
    originalK φ u-constant φ=regularK u+∫t in (0:ℝ)..φ,limitSlope u t:=by
  have B:φ<π:=by linarith [Real.pi_pos]
  have F:=actual_slope_integral_limit u φ P P1 U
  have L:Tendsto (fun r:ℝ=>dampedDiff r u φ) (𝓝[<] (1:ℝ))
      (𝓝 (originalK φ u-constant φ)):=by
    have C: Tendsto (fun r:ℝ=>dampedDiff r u φ) (𝓝[<] (1:ℝ))
      (𝓝 (originalK φ u-originalK φ 0)):=(actual_Abel P B u).sub (actual_Abel P B 0)
    rwa [original_zero] at C
  have J:=actual_origin_Abel u
  rw [actual_origin_value] at J
  have G:=L.sub J
  have G':Tendsto (fun r:ℝ=>dampedDiff r u φ-dampedDiff r u 0)
      (𝓝[<] (1:ℝ)) (𝓝 (∫t in (0:ℝ)..φ,limitSlope u t)):=by
    apply F.congr'
    filter_upwards [near_radial] with r R
    exact (actual_regulated_FTC r u φ R.1 R.2).symm
  have E:=tendsto_nhds_unique G G'
  linear_combination E

#print axioms actual_origin_value
#print axioms actual_finite_part
end AdS5CFT4.Localization.CurvatureTiltKernel
