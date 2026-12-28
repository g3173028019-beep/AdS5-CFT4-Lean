import AdS5CFT4.Moduli.SchwingerFreeJacobi
/-! The axisymmetric normal sector has a negative direction and
no two-dimensional subspace can be negative definite. The
boundary evaluation functional has rank one; its zero kernel
has positive bulk quadratic form. This is a quadratic-form
index statement, not a complete eigenvalue resolution. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Set MeasureTheory
open scoped Interval

def radialQ(U:ℝ)(f fp:ℝ→ℝ):ℝ:=
  (∫s in (0:ℝ)..U,sinh s*((fp s)^2+2*(f s)^2))-cosh U*(f U)^2

theorem actual_negative_radial(U:ℝ):radialQ U cosh sinh=-cosh U:=by
  have I(s:ℝ):HasDerivAt (fun t:ℝ=>sinh t^2*cosh t)
      (sinh s*(sinh s^2+2*cosh s^2)) s:=by
    convert ((hasDerivAt_sinh s).pow 2).mul (hasDerivAt_cosh s) using 1
    simp only [Pi.pow_apply]
    ring
  unfold radialQ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>I s)
    (by exact (show Continuous (fun s:ℝ=>sinh s*(sinh s^2+2*cosh s^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num
  linear_combination -cosh U*cosh_sq_sub_sinh_sq U

theorem radial_negative(U:ℝ):radialQ U cosh sinh<0:=by
  rw [actual_negative_radial];exact neg_neg_of_pos (cosh_pos U)

theorem radial_zero_boundary {U:ℝ}(Up:0≤U)(f fp:ℝ→ℝ)(h:f U=0):
    0≤radialQ U f fp:=by
  unfold radialQ
  rw [h]
  simp only [zero_pow (by decide:2≠0),mul_zero,sub_zero]
  apply intervalIntegral.integral_nonneg Up
  intro s hs
  have H:=sinh_nonneg_iff.mpr hs.1
  positivity

theorem radial_zero_boundary_strict {U:ℝ}(Up:0<U)(f fp:ℝ→ℝ)(h:f U=0)
    (fc:Continuous f)(pc:Continuous fp)(fnz:∃s∈Ioo 0 U,f s≠0):
    0<radialQ U f fp:=by
  unfold radialQ
  rw [h]
  simp only [zero_pow (by decide:2≠0),mul_zero,sub_zero]
  have H:Continuous (fun s:ℝ=>sinh s*(fp s^2+2*f s^2)):=by fun_prop
  apply intervalIntegral.integral_pos Up H.continuousOn
  · intro s hs;positivity [sinh_nonneg_iff.mpr hs.1.le]
  · obtain ⟨s,hs,hf⟩:=fnz
    refine ⟨s,Ioo_subset_Icc_self hs,?_⟩
    exact mul_pos (sinh_pos_iff.mpr hs.1) (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hf)))

theorem no_two_negative_directions {U:ℝ}(Up:0≤U)(f g fp gp:ℝ→ℝ)
    (hf:radialQ U f fp<0)(hg:radialQ U g gp<0):
    ∃ a b:ℝ,(a≠0∨b≠0) ∧
      0≤radialQ U (fun t=>a*f t+b*g t) (fun t=>a*fp t+b*gp t):=by
  have A:f U≠0:=fun h=>(not_lt_of_ge (radial_zero_boundary Up f fp h)) hf
  refine ⟨g U,-f U,Or.inr (neg_ne_zero.mpr A),?_⟩
  apply radial_zero_boundary Up
  ring

#print axioms radial_negative
#print axioms radial_zero_boundary_strict
#print axioms no_two_negative_directions
end AdS5CFT4.Moduli.SchwingerFree
