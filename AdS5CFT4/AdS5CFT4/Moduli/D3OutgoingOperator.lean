import AdS5CFT4.Moduli.D3OutgoingKernel

/-! A Bielecki-weighted Volterra operator for exact D3 transport,
on arbitrary finite s=1/x intervals. The oscillatory endpoint has
measure zero; the integrals are honest Bochner integrals of both
complex amplitudes, including their phases. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter MeasureTheory
open scoped Topology
def lift (X:Ban)(t:ℝ):V2:=X (clip t)
theorem lift_ct(X:Ban):Continuous (lift X):=X.continuous.comp AdS5CFT4.Gauge.ShearVolterra.clipC
def integ(k a R:ℝ)(X:Ban)(t:ℝ):V2:=Real.exp (k*t) • G a R t (lift X t)
theorem c_pos(a:ℝ){R:ℝ}(hr:0<R):0<cBound a R:=by unfold cBound;positivity
theorem integ_bound {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban){t:ℝ}(hh:t∈Icc 0 1):
    ‖integ k a R X t‖≤Real.exp (k*t)*(cBound a R*‖X‖) :=by
  rw [integ,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((bound_G a hr hh.1 hh.2 _).trans
      (mul_le_mul_of_nonneg_left (X.norm_coe_le_norm _) (c_pos a hr).le)) (Real.exp_pos _).le
theorem integ_int {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban){s:ℝ}(hs:s∈Icc 0 1):
    IntervalIntegrable (integ k a R X) volume 0 s :=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
  have meas:Measurable (integ k a R X):=by
    have w:Measurable (fun t:ℝ↦Real.exp (k*t)):=by fun_prop
    exact w.smul (G_meas a R _ (lift_ct X).measurable)
  apply Integrable.mono' (g:=fun _↦Real.exp k*(cBound a R*‖X‖)) (integrableOn_const (by simp)) meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h
  have e:=integ_bound hk a hr X ⟨h.1.le,h.2.trans hs.2⟩
  exact e.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk.le (h.2.trans hs.2)))
    (mul_nonneg (c_pos a hr).le (norm_nonneg _)))
def opAt(k a R:ℝ)(X:Ban)(s:ℝ):V2:=
  Real.exp (-k*s) • (∫ t in 0..s,integ k a R X t)
theorem op_ct {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban):ContinuousOn (opAt k a R X) (Icc 0 1):=by
  have h:=intervalIntegral.continuousOn_primitive_interval' (integ_int hk a hr X (s:=1) ⟨zero_le_one,le_rfl⟩) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h
  have w:ContinuousOn (fun t:ℝ↦Real.exp (-k*t)) (Icc 0 1):=by fun_prop
  exact w.smul h
def op {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban):Ban where
  toFun s:=opAt k a R X s
  continuous_toFun:=continuousOn_iff_continuous_restrict.mp (op_ct hk a hr X)
theorem exp_mass {k s:ℝ}(hk:0<k):
    (∫t in (0:ℝ)..s,Real.exp (k*t))=(Real.exp (k*s)-1)/k :=by
  have d(t:ℝ):HasDerivAt (fun u:ℝ↦Real.exp (k*u)/k) (Real.exp (k*t)) t:=by
    have dd:=(((hasDerivAt_id t).const_mul k).exp).div_const k
    simpa [mul_div_cancel_right₀ _ hk.ne'] using dd
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=s) (fun t _↦d t)
    (f':=fun t↦Real.exp (k*t)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [sub_div] using eq
theorem oppt {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X:Ban)(s:Seg):
    ‖op hk a hr X s‖≤(cBound a R/k)*‖X‖ :=by
  have c:=c_pos a hr
  have i:=integ_int hk a hr X s.property
  have b:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=integ k a R X) s.property.1
  have h2:IntervalIntegrable (fun t:ℝ↦Real.exp (k*t)*(cBound a R*‖X‖)) volume 0 (s:ℝ):=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have cmp:=intervalIntegral.integral_mono_on s.property.1 i.norm h2
    (fun t ht↦integ_bound hk a hr X ⟨ht.1,ht.2.trans s.property.2⟩)
  rw [intervalIntegral.integral_mul_const,exp_mass hk] at cmp
  change ‖Real.exp (-k*(s:ℝ)) • (∫t in 0..(s:ℝ),integ k a R X t)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (b.trans cmp) (Real.exp_pos _).le).trans
  rw [neg_mul,Real.exp_neg]
  have e:=Real.exp_pos (k*s)
  field_simp
  nlinarith [mul_nonneg c.le (norm_nonneg X)]

theorem op_diff {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(X Y:Ban)(s:Seg):
    op hk a hr (X-Y) s=op hk a hr X s-op hk a hr Y s :=by
  have eq(t:ℝ):integ k a R (X-Y) t=integ k a R X t-integ k a R Y t:=by simp [integ,lift,G_sub,smul_sub]
  change Real.exp (-k*(s:ℝ)) • (∫t in 0..(s:ℝ), integ k a R (X-Y) t) = opAt k a R X s-opAt k a R Y s
  unfold opAt
  simp_rw [eq];rw [intervalIntegral.integral_sub (integ_int hk a hr X s.property) (integ_int hk a hr Y s.property),smul_sub]

#print axioms oppt
end AdS5CFT4.Moduli.Absorb.Outer
