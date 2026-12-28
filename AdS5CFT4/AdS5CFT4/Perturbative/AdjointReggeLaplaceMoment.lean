import AdS5CFT4.Perturbative.BFKLSpectralPeriods
import AdS5CFT4.Perturbative.BFKLNLOBetaIntegral

/-! First real Fourier–Laplace moment obtained from the actual
complex exponential by a proved derivative and vanishing endpoint.
This supplies the radial logarithmic term in the nonzero BFKL
angular harmonics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real Complex MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_lap_moment {a:ℝ}(A:0<a)(w:ℝ):
    IntegrableOn (fun x:ℝ=>x*Real.exp (-a*x)*Real.cos (w*x)) (Ioi 0) ∧
      (∫x in Ioi 0,x*Real.exp (-a*x)*Real.cos (w*x))=(a^2-w^2)/(a^2+w^2)^2:=by
  let z:ℂ:= -(a:ℂ)+Complex.I*w
  let f:ℝ→ℂ:=fun x=>(x:ℂ)*Complex.exp (z*x)
  let g:ℝ→ℂ:=fun x=>Complex.exp (z*x)
  have R:z.re<0:=by simpa [z,Complex.mul_re] using neg_lt_zero.mpr A
  have G:IntegrableOn g (Ioi 0):=integrableOn_exp_mul_complex_Ioi R 0
  have H:IntegrableOn f (Ioi 0):=by
    apply (Regge.NLO.lap_L1 A).mono'
    · unfold f;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
      unfold f Regge.NLO.lap
      rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos X]
      have E:(z*(x:ℂ)).re= -(a*x):=by simp [z,Complex.mul_re]
      rw [E]
  have D(x:ℝ):HasDerivAt f (g x+z*f x) x:=by
    have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) x:=by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
    have V:HasDerivAt (fun t:ℝ=>Complex.exp (z*t)) (Complex.exp (z*x)*z) x:=by
      simpa using (U.const_mul z).cexp
    convert U.mul V using 1 <;>unfold f g <;>ring
  have I:IntegrableOn (fun x=>g x+z*f x) (Ioi 0):=G.add (H.const_mul _)
  have Z:=tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _=>D x) I H
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>D x) I Z
  have F:(∫x in Ioi 0,f x)=z⁻¹^2:=by
    have NZ:z≠0:=by intro N;rw [N] at R;simp at R
    rw [integral_add G (H.const_mul _),integral_const_mul] at E
    unfold g at E
    rw [integral_exp_mul_complex_Ioi R] at E
    have E₀:0-(f 0)=0:=by simp [f]
    rw [E₀] at E
    have W:z*(∫x in Ioi 0,f x)=z⁻¹:=by
      have E₁: -z⁻¹+z*(∫x in Ioi 0,f x)=0:=by simpa [div_eq_mul_inv] using E
      linear_combination E₁
    calc
      _=z⁻¹*(z*(∫x in Ioi 0,f x)):=by field_simp
      _=_:=by rw [W];ring
  have V(x:ℝ):(f x).re=x*Real.exp (-a*x)*Real.cos (w*x):=by
    unfold f;rw [Complex.mul_re,Complex.exp_re];simp [z,Complex.mul_re,Complex.mul_im];ring
  refine ⟨H.re.congr (Eventually.of_forall V),?_⟩
  simp_rw [←V]
  change (∫x:ℝ in Ioi 0,RCLike.re (f x))=_
  rw [integral_re H,F]
  simp [pow_two,Complex.mul_re,Complex.normSq_apply,z]
  field_simp [show a*a+w*w≠0 by nlinarith [sq_nonneg w]]
  <;>ring

#print axioms actual_lap_moment
end AdS5CFT4.Perturbative.AdjointRegge
