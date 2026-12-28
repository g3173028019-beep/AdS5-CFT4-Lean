import AdS5CFT4.Protected.HKLLCompactPolar

/-! Literal four-real-coordinate complex moments under the compact
HKLL weight. Wick fixes the angular combinatorics, and a distinct
Beta radial integral fixes the measure normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open MeasureTheory Set Real Complex
open scoped BigOperators

def vField(v:V4)(x:T):ℂ:=bilinear v (xy x)
lemma v_hom(v:V4)(n:ℕ)(r:ℝ)(x:T):
    vField v (r • x)^n=(r:ℂ)^n*vField v x^n:=by
  unfold vField
  rw [←cartesian_read,←cartesian_read,packed_hom,mul_pow]
lemma gaussian_v(v:V4)(n:ℕ):
    (∫x:T,vField v x^n*(gaussianRad ‖x‖:ℝ))=∫x:T,flatRaw n (left v) (right v) x:=by
  apply integral_congr_ae
  filter_upwards with x
  simp only [vField,flatRaw,gaussianRad,cartesian_read]
theorem compact_even(d:ℝ)(hd:3<d)(v:V4)(m:ℕ):
    compactMoment d (2*m) (fun x=>vField v x^(2*m))=
      (π:ℂ)^2*(Real.Gamma (d-3):ℂ)*((2*m).factorial:ℂ)/
       (4^m*(m.factorial:ℂ)*(Real.Gamma (d-1+(m:ℝ)):ℂ))*(bilinear v v)^m:=by
  rw [compact_gaussian_ratio d hd _ _ (fun r _ x=>v_hom v _ r x),gaussian_v,flat_even,complex_covariance]
  push_cast
  rw [show 2*(m:ℝ)/2+d-1=d-1+(m:ℝ) by ring,div_pow]
  ring
theorem compact_odd(d:ℝ)(hd:3<d)(v:V4)(m:ℕ):
    compactMoment d (2*m+1) (fun x=>vField v x^(2*m+1))=0:=by
  rw [compact_gaussian_ratio d hd _ _ (fun r _ x=>v_hom v _ r x),gaussian_v,flat_odd,mul_zero]
def volumeWeight(d:ℝ)(x:T):ℝ:=compactRad d ‖x‖
lemma weight_nonneg(d:ℝ)(x:T):0≤volumeWeight d x:=by
  unfold volumeWeight compactRad
  split_ifs with H
  · exact Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _
  · exact le_rfl
lemma weight_meas(d:ℝ):Measurable (volumeWeight d):=by
  unfold volumeWeight compactRad
  let s:Set T:={x|‖x‖<1}
  have S:MeasurableSet s:=(isOpen_lt continuous_norm continuous_const).measurableSet
  have E:(fun x:T=>if ‖x‖<1 then (1-‖x‖^2)^(d-4) else 0)=s.indicator (fun x=>Real.exp (Real.log (1-‖x‖^2)*(d-4))):=by
    ext x
    by_cases h:‖x‖<1
    · simp only [h,if_true,Set.indicator_of_mem (show x∈s from h)]
      rw [Real.rpow_def_of_pos (show 0<1-‖x‖^2 by nlinarith [norm_nonneg x])]
    · simp [s,h]
  rw [E]
  exact (by fun_prop:Measurable (fun x:T=>Real.exp (Real.log (1-‖x‖^2)*(d-4)))).indicator S
set_option maxHeartbeats 600000 in
lemma actual_weight_mass(d:ℝ)(hd:3<d):
    (∫x:T,volumeWeight d x)=π^2*Real.Gamma (d-3)/Real.Gamma (d-1):=by
  have H:=compact_even d hd (0:V4) 0
  unfold compactMoment at H
  norm_num at H
  rw [integral_complex_ofReal] at H
  apply Complex.ofReal_injective
  push_cast
  simpa [volumeWeight] using H
lemma weight_integrable(d:ℝ)(hd:3<d):Integrable (volumeWeight d) :=by
  by_contra H
  have J:=actual_weight_mass d hd
  rw [integral_undef H] at J
  have P:0<π^2*Real.Gamma (d-3)/Real.Gamma (d-1):=
    div_pos (mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))) (Gamma_pos_of_pos (by linarith))
  linarith
lemma xy_bound(x:T)(i:Fin 4):‖xy x i‖≤‖x‖:=by
  fin_cases i
  · exact (by simpa [xy,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_re_le_norm (x 0) : ‖xy x 0‖≤‖x 0‖).trans (PiLp.norm_apply_le x 0)
  · exact (by simpa [xy,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_im_le_norm (x 0) : ‖xy x 1‖≤‖x 0‖).trans (PiLp.norm_apply_le x 0)
  · exact (by simpa [xy,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_re_le_norm (x 1) : ‖xy x 2‖≤‖x 1‖).trans (PiLp.norm_apply_le x 1)
  · exact (by simpa [xy,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_im_le_norm (x 1) : ‖xy x 3‖≤‖x 1‖).trans (PiLp.norm_apply_le x 1)
def vBound(v:V4):ℝ:=∑i:Fin 4,‖v i‖
lemma v_bound_nonneg(v:V4):0≤vBound v:=Finset.sum_nonneg fun i _=>norm_nonneg _
lemma v_bound(v:V4)(x:T):‖vField v x‖≤vBound v*‖x‖:=by
  unfold vField bilinear vBound
  calc ‖∑i:Fin 4,v i*xy x i‖ ≤ ∑i:Fin 4,‖v i*xy x i‖:=norm_sum_le _ _
       _≤∑i:Fin 4,‖v i‖*‖x‖:=Finset.sum_le_sum fun i _=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (xy_bound x i) (norm_nonneg _)
       _=_:=(Finset.sum_mul _ _ _).symm
#print axioms compact_even
#print axioms compact_odd
#print axioms weight_integrable
#print axioms v_bound
end AdS5CFT4.Protected.HKLL
