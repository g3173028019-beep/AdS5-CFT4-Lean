import AdS5CFT4.Gauge.StripVacuumCausal
/-! Actual spatial inclusion of the strip's causal wedge in its
selected RT wedge. A quantitative elementary bound C≤2/3 ensures
Tail(t)^2+t² is strictly increasing throughout 0<t≤C. This proves
the true RT strip profile encloses the causal semicircle on the
t=0 slice, with a nonempty radial shadow. The result concerns
the already checked invariant RT branch, not arbitrary regions. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter
open scoped Topology
theorem tail_slope_small {t:ℝ}(tp:0<t)(tc:t≤widthConst):
    tail t*slope t<t:=by
  have W:=width_at_most_two_thirds
  have T:t≤2/3:=tc.trans W
  have ht:t∈Ioo (0:ℝ) 1:=⟨tp,T.trans_lt (by norm_num)⟩
  have P:tail t≤2/3:=(tail_upper ht).trans W
  have B:t^2≤4/9:=by
    have E:=pow_le_pow_left₀ tp.le T 2
    nlinarith
  have A:t^6≤(2/3:ℝ)^6:=pow_le_pow_left₀ tp.le T 6
  have D:1/2<sqrt (1-t^6):=(lt_sqrt (by norm_num)).mpr (by nlinarith)
  have G:=mul_le_mul_of_nonneg_right P (sq_nonneg t)
  have C:tail t*t^2<sqrt (1-t^6):=by nlinarith
  unfold slope
  rw [←mul_div_assoc]
  apply (div_lt_iff₀ (sqrt_pos.mpr (gap_pos ht))).mpr
  have E:=mul_lt_mul_of_pos_right C tp
  nlinarith
theorem radial_circle_strict {t:ℝ}(tp:0<t)(tc:t≤widthConst):
    widthConst^2<tail t^2+t^2:=by
  let f:=fun t:ℝ=>tail t^2+t^2
  have hi:widthConst<1:=width_at_most_two_thirds.trans_lt (by norm_num)
  have C:ContinuousOn f (Icc 0 widthConst):=by
    exact (((tail_cont.mono (Icc_subset_Icc_right hi.le)).pow 2).add ((continuous_id.pow 2).continuousOn))
  have M:StrictMonoOn f (Icc 0 widthConst):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) C
    intro t ht
    rw [interior_Icc] at ht
    have D:HasDerivAt f (2*t-2*tail t*slope t) t:=by
      unfold f
      apply (((tail_jet ⟨ht.1,ht.2.trans hi⟩).pow 2).fun_add (hasDerivAt_pow 2 t)).congr_deriv
      ring
    rw [D.deriv]
    linarith [tail_slope_small ht.1 ht.2.le]
  have E:=M ⟨le_rfl,width_positive.le⟩ ⟨tp.le,tc⟩ tp
  unfold f at E
  simpa [tail_at_zero] using E
theorem rt_interior_encloses {w z:ℝ}(wp:0<w)(zp:0<z)(zr:z≤w/2):
    (w/2)^2<(physicalX (turningRadius w) z)^2+z^2:=by
  let s:=turningRadius w
  have sp:0<s:=true_radius_pos wp
  have E:s*widthConst=w/2:=by unfold s turningRadius;field_simp [width_positive.ne'] <;>ring
  have t:z/s≤widthConst:=(div_le_iff₀ sp).mpr (by linarith)
  have A:=mul_lt_mul_of_pos_left (radial_circle_strict (div_pos zp sp) t) (sq_pos_of_pos sp)
  change (w/2)^2<(physicalX s z)^2+z^2
  rw [←E]
  unfold physicalX
  convert A using 1 <;>field_simp [sp.ne'] <;>ring
theorem actual_causal_point_inside_RT {w x z:ℝ}(wp:0<w)(zp:0<z)
    (C:sqrt (x^2+z^2)≤w/2):
    |x|<physicalX (turningRadius w) z:=by
  let s:=turningRadius w
  have S:x^2+z^2≤(w/2)^2:=((sqrt_le_iff).mp C).2
  have Z:z≤w/2:=(sq_le_sq₀ zp.le (by positivity)).mp (by nlinarith [sq_nonneg x])
  have E:=rt_interior_encloses wp zp Z
  have sp:0<s:=true_radius_pos wp
  have T:z/s≤widthConst:=by
    apply (div_le_iff₀ sp).mpr
    have A:s*widthConst=w/2:=by unfold s turningRadius;field_simp [width_positive.ne'] <;>ring
    linarith
  have ht:z/s∈Ioo (0:ℝ) 1:=⟨div_pos zp sp,T.trans_lt (width_at_most_two_thirds.trans_lt (by norm_num))⟩
  have X:0≤physicalX s z:=mul_nonneg sp.le (tail_nonneg ht)
  apply (sq_lt_sq₀ (abs_nonneg x) X).mp
  rw [sq_abs]
  change x^2<(physicalX (turningRadius w) z)^2
  linarith
theorem causal_shadow {w:ℝ}(wp:0<w):
    ∃z:ℝ,w/2<z ∧ z<turningRadius w ∧ 0≤physicalX (turningRadius w) z ∧
      ¬sqrt ((0:ℝ)^2+z^2)≤w/2:=by
  let s:=turningRadius w
  have sp:0<s:=true_radius_pos wp
  have A:s*widthConst=w/2:=by unfold s turningRadius;field_simp [width_positive.ne'] <;>ring
  have B:w/2<s:=by rw [←A];exact mul_lt_of_lt_one_right sp (width_at_most_two_thirds.trans_lt (by norm_num))
  let z:=(w/2+s)/2
  have Z1:w/2<z:=by unfold z;linarith
  have Z2:z<s:=by unfold z;linarith
  have Zp:0<z:=by linarith
  have H:z/s∈Ioo (0:ℝ) 1:=⟨div_pos Zp sp,(div_lt_one sp).mpr Z2⟩
  refine ⟨z,Z1,Z2,mul_nonneg sp.le (tail_nonneg H),?_⟩
  rw [zero_pow (by decide:2≠0),zero_add,sqrt_sq Zp.le]
  exact not_le.mpr Z1
theorem actual_path_causal_in_RT {a b w:ℝ}(P:CausalPath a b)(wp:0<w)(zp:0<P.Z b)
    (Z0:P.Z a=0)(T0:P.T b=0)(diamond:|P.T a|+|P.X a|≤w/2):
    |P.X b|<physicalX (turningRadius w) (P.Z b):=
  actual_causal_point_inside_RT wp zp (causal_strip_bound P Z0 T0 diamond)
#print axioms radial_circle_strict
#print axioms actual_path_causal_in_RT
#print axioms causal_shadow
end AdS5CFT4.Gauge.StripVacuum
