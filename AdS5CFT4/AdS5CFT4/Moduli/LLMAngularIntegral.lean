import AdS5CFT4.Moduli.LLMCircularGeometry
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Angular part of the actual LLM polar-area kernel, derived from the
analytic circle Poisson formula. The second angular moment follows by
integrating an explicit periodic total derivative, not differentiating
an assumed closed form in a parameter. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set Filter MeasureTheory Metric
open scoped Topology
def denAngle(a b θ:ℝ):ℝ:=a-b*cos θ
theorem circle_dist(q θ:ℝ):‖circleMap 0 1 θ-(q:ℂ)‖^2=1-2*q*cos θ+q^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,circleMap_zero]
  simp only [Complex.ofReal_one,one_mul,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    sub_zero,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  nlinarith only [Real.sin_sq_add_cos_sq θ]
theorem circle_inverse {q:ℝ}(hq:|q|<1):
    (1-q^2)*(∫θ in 0..2*π,(1-2*q*cos θ+q^2)⁻¹)=2*π:=by
  have mem:(q:ℂ)∈ball (0:ℂ) 1:=by simpa [Metric.mem_ball] using hq
  have h:DiffContOnCl ℂ (fun _:ℂ↦(1:ℂ)) (ball 0 1):=diffContOnCl_const
  have e:=h.circleAverage_poissonKernel_smul' mem
  simp only [circleAverage_def,sub_zero,norm_circleMap_zero,abs_one,one_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,circle_dist,Complex.real_smul,mul_one] at e
  rw [intervalIntegral.integral_ofReal] at e
  have t:=congrArg Complex.re e
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re] at t
  have pull:(∫θ in 0..2*π,(1-q^2)/(1-2*q*cos θ+q^2))=
      (1-q^2)*(∫θ in 0..2*π,(1-2*q*cos θ+q^2)⁻¹):=by simp_rw [div_eq_mul_inv];rw [intervalIntegral.integral_const_mul]
  rw [pull] at t;field_simp at t;simpa only [one_div] using t
theorem inv_angular {a b d:ℝ}(hb:0≤b)(hab:b<a)(hd:0<d)(sq:d^2=a^2-b^2):
    (∫θ in 0..2*π,(denAngle a b θ)⁻¹)=2*π/d :=by
  have a0:=hb.trans_lt hab
  let q:=b/(a+d)
  let m:=(a+d)/2
  have m0:0<m:=by unfold m;positivity
  have q0:0≤q:=by unfold q;positivity
  have q1:q<1:=by unfold q;apply (div_lt_one (by positivity)).mpr;linarith
  have s:=circle_inverse (q:=q) (by rwa [abs_of_nonneg q0])
  have h1:m*(1-q^2)=d:=by unfold m q;field_simp;nlinarith only [sq]
  have h2:m*(1+q^2)=a:=by unfold m q;field_simp;nlinarith only [sq]
  have h3:2*m*q=b:=by unfold m q;field_simp
  have fac(θ:ℝ): denAngle a b θ=m*(1-2*q*cos θ+q^2):=by
    unfold denAngle;linear_combination -h2+(cos θ)*h3
  simp_rw [fac,mul_inv_rev]
  rw [intervalIntegral.integral_mul_const]
  field_simp;linear_combination (norm:=ring_nf) m*s - (∫θ in 0..2*π,(1-2*q*cos θ+q^2)⁻¹)*h1

theorem angle_positive {a b:ℝ}(hb:0≤b)(h:b<a)(θ:ℝ):0<denAngle a b θ:=by
  have le: b*cos θ≤b:=mul_le_of_le_one_right hb (cos_le_one _)
  unfold denAngle;linarith

/-- Moments of the actual positive squared angular denominator, including its
first cosine harmonic for the LLM polar gauge field. -/
theorem squared_angular {a b d:ℝ}(hb:0≤b)(hab:b<a)(hd:0<d)(sq:d^2=a^2-b^2):
    (∫θ in 0..2*π,1/(denAngle a b θ)^2)=2*π*a/d^3 ∧
    (∫θ in 0..2*π,cos θ/(denAngle a b θ)^2)=2*π*b/d^3 :=by
  have pos:=angle_positive hb hab
  let F:=fun θ↦1/(denAngle a b θ)^2
  let G:=fun θ↦cos θ/(denAngle a b θ)^2
  have fc:Continuous F:=by unfold F denAngle;fun_prop (disch:=exact fun θ↦pow_ne_zero _ (pos θ).ne')
  have gc:Continuous G:=by unfold G denAngle;fun_prop (disch:=exact fun θ↦pow_ne_zero _ (pos θ).ne')
  have fd(t:ℝ):HasDerivAt (fun θ↦sin θ/denAngle a b θ) (a*G t-b*F t) t:=by
    have j:HasDerivAt (denAngle a b) (0-b*(-sin t)) t:=(hasDerivAt_const _ a).sub ((hasDerivAt_cos t).const_mul b)
    apply ((hasDerivAt_sin t).div j (pos t).ne').congr_deriv
    have nz:denAngle a b t≠0:=(pos t).ne'
    unfold G F;field_simp [nz];unfold denAngle;linear_combination (norm:=ring_nf) -b*(sin_sq_add_cos_sq t)
  have eq0:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _↦fd t) (((gc.const_mul a).sub (fc.const_mul b)).intervalIntegrable _ _)
  simp only [sin_two_pi,sin_zero,zero_div,sub_zero] at eq0
  rw [intervalIntegral.integral_sub ((gc.const_mul _).intervalIntegrable _ _) ((fc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at eq0
  have fac(t:ℝ):(denAngle a b t)⁻¹=a*F t-b*G t:=by
    have hp:denAngle a b t≠0:=(pos t).ne'
    unfold G F;field_simp;unfold denAngle;ring
  have eq:=inv_angular hb hab hd sq
  simp_rw [fac] at eq
  rw [intervalIntegral.integral_sub ((fc.const_mul _).intervalIntegrable _ _) ((gc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at eq
  field_simp at eq
  change (∫θ in 0..2*π,F θ)=2*π*a/d^3 ∧ (∫θ in 0..2*π,G θ)=2*π*b/d^3
  constructor
  · field_simp;linear_combination (norm:=ring_nf) a*eq + b*d*eq0 + d*(∫θ in 0..2*π,F θ)*sq
  · field_simp;linear_combination (norm:=ring_nf) b*eq + a*d*eq0 + d*(∫θ in 0..2*π,G θ)*sq
#print axioms squared_angular
end AdS5CFT4.Moduli.LLM
