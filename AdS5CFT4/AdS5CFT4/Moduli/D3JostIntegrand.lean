import AdS5CFT4.Moduli.D3JostContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Uniform Gamma domination and differentiated real-radial jets
for the outgoing rotated-Laplace representation on x>0. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
def axis (x t:ℝ):ℂ:=2*(x:ℂ)+I*(t:ℂ)
def factor(q x t:ℝ):ℂ:=(base t:ℂ)*(axis x t)^(q:ℂ)
def J(q x:ℝ):ℂ:=∫t in Ioi (0:ℝ),factor q x t
def dom(c t:ℝ):ℝ:=base t*(c⁻¹+1+32*c^2+2*t^2)

theorem Jp(x:ℝ):J p x=moment (2*x) 1:=by
  simp [J,moment,factor,integrand,ray,axis]
theorem positive_re {x:ℝ}(hx:0<x)(t:ℝ):(axis x t)∈Complex.slitPlane :=
  Or.inl (by simp [axis];linarith)
theorem factor_d(q x t:ℝ)(hx:0<x):
    HasDerivAt (fun u:ℝ↦factor q u t) ((2*(q:ℂ))*factor (q-1) x t) x :=by
  have h:HasDerivAt (fun z:ℂ↦2*z+I*(t:ℂ)) 2 (x:ℂ):=by
    simpa using ((hasDerivAt_id (x:ℂ)).const_mul 2).add_const (I*(t:ℂ))
  have diff:=(h.cpow_const (c:=(q:ℂ)) (positive_re hx t)).comp_ofReal.const_mul (base t:ℂ)
  convert diff using 1 <;> first | rfl | (simp [axis,factor];ring)

theorem factor_ct(q x:ℝ)(hx:0<x): ContinuousOn (factor q x) (Ioi 0) :=by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ac:ContinuousAt (axis x) t:=by unfold axis;fun_prop
  have pow:ContinuousAt (fun z:ℂ↦z^(q:ℂ)) (axis x t):=
    (Complex.hasStrictDerivAt_cpow_const (positive_re hx t)).hasDerivAt.continuousAt
  have bc:ContinuousAt (fun t:ℝ↦(base t:ℂ)) t:=by unfold base p;fun_prop (disch:=positivity)
  exact bc.mul (pow.comp ac)

theorem dom_integrable(c:ℝ):IntegrableOn (dom c) (Ioi 0):=by
  have t1:=native_integrable p (by norm_num [p])
  have t2:=native_integrable (p+2) (by norm_num [p])
  apply ((t1.const_mul (c⁻¹+1+32*c^2)).add (t2.const_mul 2)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change 0<t at ht;simp [base,dom,Real.rpow_add ht];ring

theorem factor_bound {c x t q:ℝ}(cp:0<c)(hx:c/2<x)(h2:x<2*c)(ht:0<t)
    (q1:-1≤q)(q2:q≤2): ‖factor q x t‖≤dom c t :=by
  have x0:0<x:=by linarith
  have e:2*x≤‖axis x t‖:=by simpa [axis] using Complex.re_le_norm (axis x t)
  have lo:c≤‖axis x t‖:=by linarith
  have nz:=cp.trans_le lo
  have u:‖axis x t‖≤4*c+t:=by
    apply (norm_add_le _ _).trans
    simp [Complex.norm_real,abs_of_pos x0,abs_of_pos ht,norm_mul,Real.norm_eq_abs];linarith
  simp only [factor,dom,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (base_pos ht.le),
    Complex.norm_cpow_real]
  apply mul_le_mul_of_nonneg_left _ (base_pos ht.le)
  by_cases h:‖axis x t‖≤1
  · have s:=Real.rpow_le_rpow_of_exponent_ge nz h q1
    rw [Real.rpow_neg_one] at s
    exact s.trans ((inv_le_inv₀ nz cp).mpr lo |>.trans (by nlinarith [sq_nonneg c,sq_nonneg t]))
  · have s:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) q2
    norm_num at s
    have u2:=sq_le_sq₀ nz.le (by positivity :0≤4*c+t) |>.mpr u
    nlinarith [sq_nonneg (4*c-t),inv_pos.mpr cp]

theorem factor_integrable {q x:ℝ}(hx:0<x)(q1:-1≤q)(q2:q≤2):
    IntegrableOn (factor q x) (Ioi 0) :=by
  apply (dom_integrable x).mono' ((factor_ct q x hx).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using
    factor_bound hx (by linarith) (by linarith) ht q1 q2

#print axioms factor_integrable
end AdS5CFT4.Moduli.Absorb.Jost
