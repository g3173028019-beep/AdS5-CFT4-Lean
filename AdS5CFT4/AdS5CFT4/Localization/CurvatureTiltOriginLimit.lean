import AdS5CFT4.Localization.CurvatureTiltAbel
/-! Absolutely convergent radial Abel limit of the actual
subtracted kernel at φ=0. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel

def dampedOrigin(u r:ℝ)(n:ℕ):ℂ:=(r:ℂ)^(n+1)*originDiff u n

lemma damped_origin_bound(u r:ℝ)(n:ℕ)(R:0≤r)(Q:r≤1):
    ‖dampedOrigin u r n‖≤2*u^2/(p n)^3:=by
  unfold dampedOrigin
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R]
  calc
    _≤1*‖originDiff u n‖:=mul_le_mul_of_nonneg_right (pow_le_one₀ R Q) (norm_nonneg _)
    _≤_:=by rw [one_mul];exact origin_bound u n

lemma damped_origin_point(u:ℝ)(n:ℕ):
    Tendsto (fun r:ℝ=>dampedOrigin u r n) (𝓝[<] (1:ℝ)) (𝓝 (originDiff u n)):=by
  unfold dampedOrigin
  have C:Continuous (fun r:ℝ=>(r:ℂ)^(n+1)):=Complex.continuous_ofReal.pow _
  have H:Continuous (fun r:ℝ=>(r:ℂ)^(n+1)*originDiff u n):=C.mul_const _
  have L:=H.continuousAt (x:=1) |>.tendsto.mono_left
       (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  simpa only [Complex.ofReal_one,one_pow,one_mul] using L

lemma damped_origin_bind(u r:ℝ)(R:0≤r)(R1:r<1):
    dampedDiff r u 0=∑'n:ℕ,dampedOrigin u r n:=by
  unfold dampedDiff dampedKernel
  rw [←(damped_sum r u 0 R R1).tsum_sub (damped_sum r 0 0 R R1)]
  apply tsum_congr
  intro n
  unfold dampedOrigin originDiff dampedTerm
  simp only [Complex.ofReal_zero,zero_mul,mul_zero,Complex.exp_zero,mul_one]
  ring

attribute [local irreducible] dampedOrigin originDiff

theorem actual_origin_Abel(u:ℝ):
    Tendsto (fun r:ℝ=>dampedDiff r u 0) (𝓝[<] (1:ℝ))
      (𝓝 (∑'n:ℕ,originDiff u n)):=by
  have L:Tendsto (fun r:ℝ=>∑'n:ℕ,dampedOrigin u r n) (𝓝[<] (1:ℝ))
      (𝓝 (∑'n:ℕ,originDiff u n)):=by
    apply tendsto_tsum_of_dominated_convergence (f:=dampedOrigin u) (g:=originDiff u)
      (origin_summable u) (damped_origin_point u)
    filter_upwards [near_radial] with r R n
    exact damped_origin_bound u r n R.1 R.2.le
  apply L.congr'
  filter_upwards [near_radial] with r R
  exact (damped_origin_bind u r R.1 R.2).symm

#print axioms actual_origin_Abel
end AdS5CFT4.Localization.CurvatureTiltKernel
