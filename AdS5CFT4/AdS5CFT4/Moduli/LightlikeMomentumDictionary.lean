import AdS5CFT4.Moduli.LightlikeWilson
import AdS5CFT4.Moduli.LightlikeKickMeasure
/-! The independently constructed transverse probability law is normalized
to the actual classical long-string Wilson pair, not merely its Hessian.
Its transverse momentum variance per ordinary path length measures q-hat. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Real Filter Set MeasureTheory Broadening
open scoped Topology
def rate(T L H:ℝ):ℝ:=2*T*prefactor L H
def kickLaw(T L H length:ℝ):Measure (ℝ×ℝ):=law (length*rate T L H) (2*height L H)
private theorem rates{L H T m:ℝ}(hL:0<L)(hh:0<H)(ht:0<T)(hm:0<m):
    0<m*rate T L H ∧ 0<2*height L H:=by unfold rate prefactor height;constructor <;> positivity [optical_pos]
theorem transverse_dictionary {T L H m:ℝ}(hL:0<L)(hh:0<H)(ht:0<T)(hm:0<m):
    IsProbabilityMeasure (kickLaw T L H m) ∧
    (∀ u v:ℝ, (∫p,phase u v p ∂kickLaw T L H m)=
      ((exp (-m*planarAdjoint T L H (sqrt (u^2+v^2))):ℝ):ℂ)) ∧
    (∫p:ℝ×ℝ,p.1^2+p.2^2 ∂kickLaw T L H m)=m/sqrt 2*qhat T L H:=by
  obtain ⟨hp,hb⟩:=rates hL hh ht hm
  refine ⟨normalized hp hb,?_,?_⟩
  · intro u v;rw [kickLaw,fourier hp hb,exact_subtraction hL hh];unfold rate dist2
    rw [sq_sqrt (by positivity),show (2*height L H)^2+(u^2+v^2)=(u^2+v^2)+(2*height L H)^2 by ring]
    congr 2;ring
  · rw [kickLaw,second_moment hp hb,qhat_value hL hh,rate,prefactor,height]
    field_simp [hL.ne',hh.ne',optical_pos.ne',(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;> ring
/-- For a finite propagation length, a Gaussian with the same covariance
fails at *every* nonzero Fourier wavenumber. -/
theorem characteristic_nongaussian {a b z:ℝ}(ha:0<a)(hb:0<b)(hz:0<z):
    exp (-a*z/(2*b))<exp (a*b-a*sqrt (b^2+z)):=by
  apply exp_lt_exp.mpr
  have A:0<b+z/(2*b):=by positivity
  have D:sqrt (b^2+z)<b+z/(2*b):=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) A.le).mp;rw [sq_sqrt (by positivity)]
    field_simp [hb.ne'];nlinarith only [sq_pos_of_pos hz]
  calc -a*z/(2*b)=a*b-a*(b+z/(2*b)):=by ring
       _<_:=by linarith [mul_lt_mul_of_pos_left D ha]
/-- In the diffusive scaling ℓ²=z/m, m→∞, the actual characteristic
function converges to the Gaussian one. This is pointwise Fourier convergence. -/
theorem long_length {a b:ℝ}(hb:0<b)(z:ℝ):
    Tendsto (fun m:ℝ=>exp ((m*a)*b-m*a*sqrt (b^2+z/m))) atTop (𝓝 (exp (-a*z/(2*b)))):=by
  have u:Tendsto (fun m:ℝ=>z/m) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul z
  have k:=((u.const_add (b^2)).sqrt).const_add b
  have sb:sqrt (b^2)=b:=sqrt_sq hb.le
  have Z:=(tendsto_const_nhds (x:=-a*z)).div k (by simp [sb];positivity)
  apply Real.continuous_exp.continuousAt.tendsto.comp
  convert Z.congr' _ using 1
  · simp [sb];ring
  · have pos:∀ᶠ m:ℝ in atTop,0<b^2+z/m:=(u.const_add (b^2)).eventually (Ioi_mem_nhds (by simpa using sq_pos_of_pos hb))
    filter_upwards [eventually_gt_atTop (0:ℝ),pos] with m hm h
    have d:0<b+sqrt (b^2+z/m):=by positivity
    change -a*z/(b+sqrt (b^2+z/m))=_
    let S:=sqrt (b^2+z/m)
    have em:m*S^2=m*b^2+z:=by change m*(sqrt (b^2+z/m))^2=_;rw [sq_sqrt h.le];field_simp [hm.ne'] <;> ring
    apply (div_eq_iff d.ne').mpr
    change -a*z=(m*a*b-m*a*S)*(b+S)
    linear_combination a*em
#print axioms transverse_dictionary
#print axioms characteristic_nongaussian
#print axioms long_length
end AdS5CFT4.Moduli.Lightlike
