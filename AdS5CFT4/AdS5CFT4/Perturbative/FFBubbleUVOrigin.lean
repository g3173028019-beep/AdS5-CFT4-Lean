import AdS5CFT4.Perturbative.FFBubbleProperTime

/-! Measure the ultraviolet origin of the bubble pole.
The short proper-time interval 0<t<1 alone has scaled
integral tending to one uniformly across the Feynman segment.
The proof uses a genuine integral estimate; endpoint regions
of the Feynman parameter have independently verified L1 mass. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Real Set MeasureTheory Filter
open scoped Topology

def shortBubbleTime(e A:ℝ):ℝ:=∫t in (0:ℝ)..1,t^(e-1)*exp (-(A*t))

theorem short_mass_bounds {e A:ℝ}(he:0<e)(hA:0≤A):
    0≤1/e-shortBubbleTime e A ∧
      1/e-shortBubbleTime e A≤A/(e+1):=by
  have I:IntervalIntegrable (fun t:ℝ=>t^(e-1)) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have J:IntervalIntegrable (fun t:ℝ=>t^(e-1)*exp (-(A*t))) volume 0 1:=
    by simpa [mul_comm] using I.continuousOn_mul (show ContinuousOn (fun t:ℝ=>exp (-(A*t))) (uIcc 0 1) by fun_prop)
  have K:IntervalIntegrable (fun t:ℝ=>A*t^e) volume 0 1:=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul A
  have U(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      0≤t^(e-1)-t^(e-1)*exp (-(A*t)) ∧
        t^(e-1)-t^(e-1)*exp (-(A*t))≤A*t^e:=by
    rcases eq_or_lt_of_le ht.1 with h|h
    · simp [←h,zero_rpow he.ne']
    · have N:0≤A*t:=mul_nonneg hA h.le
      have L:0≤1-exp (-(A*t)):=by
        rw [sub_nonneg,←exp_zero]
        exact exp_le_exp_of_le (by linarith)
      have M:1-exp (-(A*t))≤A*t:=by linarith [one_sub_le_exp_neg (A*t)]
      have Q:t^e=t^(e-1)*t:=by rw [←rpow_add_one h.ne',show e-1+1=e by ring]
      constructor
      · rw [←mul_one_sub]
        exact mul_nonneg (rpow_nonneg h.le _) L
      · rw [←mul_one_sub,Q]
        calc
          _≤t^(e-1)*(A*t):=mul_le_mul_of_nonneg_left M (rpow_nonneg h.le _)
          _=_:=by ring
  have X:(∫t in (0:ℝ)..1,t^(e-1))=1/e:=by
    rw [integral_rpow (Or.inl (by linarith : -1<e-1)),
      show e-1+1=e by ring,one_rpow,zero_rpow he.ne',sub_zero]
  have Y:(∫t in (0:ℝ)..1,A*t^e)=A/(e+1):=by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith:-1<e)),
      one_rpow,zero_rpow (by linarith: e+1≠0),sub_zero]
    ring
  unfold shortBubbleTime
  rw [←X,←intervalIntegral.integral_sub I J]
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact (U t ht).1
  · rw [←Y]
    exact intervalIntegral.integral_mono_on zero_le_one (I.sub J) K (fun t ht=>(U t ht).2)

theorem uniform_short_UV {e Q x:ℝ}(he:0<e)(hQ:0<Q)(hx:x∈Ioo (0:ℝ) 1):
    0≤1-e*shortBubbleTime e (Q*x*(1-x)) ∧
      1-e*shortBubbleTime e (Q*x*(1-x))≤e*Q/4:=by
  have hA:0≤Q*x*(1-x):=by apply mul_nonneg (mul_nonneg hQ.le hx.1.le);linarith [hx.2]
  have M:=short_mass_bounds he hA
  have D:1-e*shortBubbleTime e (Q*x*(1-x))=
      e*(1/e-shortBubbleTime e (Q*x*(1-x))):=by field_simp [he.ne']
  rw [D]
  constructor
  · exact mul_nonneg he.le M.1
  · calc
      _≤e*(Q*x*(1-x)/(e+1)):=mul_le_mul_of_nonneg_left M.2 he.le
      _≤e*(Q/4):=by
        apply mul_le_mul_of_nonneg_left _ he.le
        apply (div_le_iff₀ (by positivity:0<e+1)).mpr
        have P:x*(1-x)≤1/4:=by nlinarith [sq_nonneg (x-1/2)]
        have R:=mul_le_mul_of_nonneg_left P hQ.le
        nlinarith
      _=_:=by ring

#print axioms short_mass_bounds
#print axioms uniform_short_UV
end AdS5CFT4.Perturbative.MinimalFF
