import AdS5CFT4.Localization.CurvatureTiltConstant
/-! Actual ordered tilted kernel and its continuous Taylor
remainder. The constant equals the Dirichlet harmonic value;
no unconditional sum is asserted for it. -/
noncomputable section
open Complex Real Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel
open AdS5CFT4.Localization.CurvatureNotebook (sine2 cosine3 sine_sum cosine_sum)

def rationalKernel(φ u:ℝ):ℂ:=
  constant φ+(u:ℂ)*(2*I*(sine2 φ:ℂ))+(u:ℂ)^2*(2*I*(cosine3 φ:ℂ))+
    (u:ℂ)^3*restSum φ u

-- The actual source ordered sum converges to this formula.
theorem actual_rational_limit {φ:ℝ}(A:0<φ)(B:φ<π)(u:ℝ):
    Tendsto (fun N:ℕ=>∑n∈range N,term φ u n) atTop (𝓝 (rationalKernel φ u)):=by
  have H:=actual_constant_limit A B
  have S:=((sine_sum φ).hasSum.tendsto_sum_nat)
  have C:=((cosine_sum φ).hasSum.tendsto_sum_nat)
  have R:Summable (fun n:ℕ=>rest φ u n):=rest_major.of_norm_bounded (fun n=>rest_bound φ u n)
  have R':=R.hasSum.tendsto_sum_nat
  have S':Tendsto (fun N:ℕ=>(∑n∈range N,Real.sin (2*φ*(n+1))/(n+1:ℝ)^2:ℝ)) atTop (𝓝 (sine2 φ)):=S
  have C':Tendsto (fun N:ℕ=>(∑n∈range N,Real.cos (2*φ*(n+1))/(n+1:ℝ)^3:ℝ)) atTop (𝓝 (cosine3 φ)):=C
  have Sc:=Complex.continuous_ofReal.continuousAt.tendsto.comp S'
  have Cc:=Complex.continuous_ofReal.continuousAt.tendsto.comp C'
  have L:=((H.add ((Sc.const_mul (2*I)).const_mul (u:ℂ))).add
    ((Cc.const_mul (2*I)).const_mul ((u:ℂ)^2))).add (R'.const_mul ((u:ℂ)^3))
  unfold rationalKernel
  apply L.congr
  intro N
  simp only [Function.comp_def]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [term_taylor φ u n]
  unfold p
  push_cast
  ring

theorem source_tilted_limit {φ:ℝ}(A:0<φ)(B:φ<π)(u:ℝ):
    Tendsto (fun N:ℕ=>Complex.exp ((2*φ*u:ℝ):ℂ)*(∑n∈range N,term φ u n))
      atTop (𝓝 (Complex.exp ((2*φ*u:ℝ):ℂ)*rationalKernel φ u)):=
  (actual_rational_limit A B u).const_mul _

#print axioms actual_rational_limit
end AdS5CFT4.Localization.CurvatureTiltKernel
